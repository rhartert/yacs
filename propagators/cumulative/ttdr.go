package cumulative

import (
	"cmp"
	"errors"
	"math"
	"slices"

	"github.com/rhartert/yacs/engine"
)

// TimeTableDisjunctive enforces the global cumulative constraint
//
//	∀ t ∈ Z: Σ_{i : start_i <= t < start_i + dur_i} demand_i <= capacity
//
// using Time-Table Disjunctive Reasoning (TTDR) from Gay, Hartert, and Schaus
// (CPAIOR 2015):
//
//   - Free-part decomposition splits each active task i into its mandatory part
//     [lst_i, earliestEnd_i) (if any) and its free part i_f with mandatory
//     overlapping interval moi(i_f) = [a, b]:
//   - With mandatory part (lst_i < earliestEnd_i): freeDur = lst_i - est_i,
//     freeEct = lst_i, and moi(i_f) = [lst_i - 1, earliestEnd_i]. Every valid
//     placement of an unfixed task i executes at a or b (extOnly = true).
//   - Without mandatory part (lst_i >= earliestEnd_i): freeDur = dur_i,
//     freeEct = earliestEnd_i, and moi(i_f) = [earliestEnd_i - 1, lst_i].
//     Every valid placement of i intersects [a, b].
//   - Propositions 6 & 7 compute the guaranteed profile consumption minCons:
//     when hasMP || (b - a) <= freeDur, every placement hits an extremity so
//     minCons = min(height(a), height(b)); otherwise minCons is the minimum
//     height across the closed interval [a, b].
//   - Algorithm 3 filters candidate pushing tasks (moiLen <= maxFreeDur and
//     ubCap - dem_i - minCons < maxDem) and candidate pushed tasks
//     (est_j < maxPushEct and minPushMoiB < freeEct_j).
//   - Whenever j cannot span [a, b] alongside i and minCons (dem_j > gap,
//     est_j <= a, freeEct_j > b), TTDR posts [start_j >= a + 1] (and
//     symmetrically in a time-mirrored pass s' = -s - dur for upper bounds).
//   - Explanations select root-entailed mandatory parts first and highest
//     demands next, lift capacity and task demands without double-spending
//     slack, and merge covering task bounds across points/segments.
type TimeTableDisjunctive struct {
	tasks    []Task
	capacity engine.IntVar

	// Cached immutable initial bounds for omitting root-entailed predicates
	// and bounding capacity/demand slack lifting.
	initStartLB []int64
	initStartUB []int64
	initDemLB   []int64
	initCapUB   int64

	// Static-model flags computed once in Init.
	constDemands    bool
	hasSharedStarts bool

	// Task snapshots in original coordinates.
	est []int64
	lst []int64
	dem []int64

	// Working-coordinate arrays for the active LB or mirrored UB pass.
	wEst     []int64
	wLst     []int64
	wEct     []int64
	wFreeDur []int64
	wFreeEct []int64
	wMoiA    []int64
	wMoiB    []int64
	wHasMP   []bool

	// Sentinel-framed mandatory-part profile for the active pass:
	// [(-∞,0), (t0,h0>0), ..., (end,0), (+∞,0)].
	// scpDirty is true when the mirrored pass reused a reversed forward profile
	// without rebuilding p.scp; explanations rebuild p.scp lazily on first push.
	mpTasks  []int
	scp      []taskTime
	ecp      []taskTime
	profile  []profileSeg
	scpDirty bool

	// Reusable Algorithm 3 candidate buffers.
	pushing []ttdrCandidate
	pushed  []int32

	// Reusable explanation-building buffers (zero steady-state allocations).
	coverAll  []int32
	coverPool []int32
	segOff    []int
	segLen    []int
	segLo     []int64
	segHi     []int64
	segAcc    []int64
	reqStamp  []uint32
	reqGen    uint32
	reqLo     []int64
	reqHi     []int64
	reqDem    []int64
	reqTasks  []int
	reasonBuf []engine.Predicate

	debug *ttdrDebug // nil in production; set only by tests
}

type ttdrCandidate struct {
	task    int32
	extOnly bool
	minCons int64
}

// ttdrDebug holds optional test-only explanation-soundness hooks.
type ttdrDebug struct {
	checkPost     func(p *TimeTableDisjunctive, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate)
	checkConflict func(p *TimeTableDisjunctive, ctx *engine.PropagationContext, reason []engine.Predicate)
}

// NewTimeTableDisjunctive creates a Time-Table Disjunctive Reasoning propagator
// over a copy of tasks.
func NewTimeTableDisjunctive(tasks []Task, capacity engine.IntVar) *TimeTableDisjunctive {
	cp := make([]Task, len(tasks))
	copy(cp, tasks)
	return &TimeTableDisjunctive{
		tasks:    cp,
		capacity: capacity,
	}
}

// Priority returns engine.PriorityGlobal + 1 so TTDR drains after TimeTableGHS.
func (p *TimeTableDisjunctive) Priority() int {
	return engine.PriorityGlobal + 1
}

// Init validates task durations, filters out inert zero-duration or
// non-positive-demand tasks, registers watches, and allocates scratch buffers.
func (p *TimeTableDisjunctive) Init(ctx *engine.InitContext) error {
	if err := p.filterActiveTasks(ctx); err != nil {
		return err
	}
	p.initBoundsAndWatches(ctx)
	p.allocScratch()
	return nil
}

func (p *TimeTableDisjunctive) filterActiveTasks(ctx *engine.InitContext) error {
	active := p.tasks[:0]
	for _, t := range p.tasks {
		if t.Duration < 0 {
			return errors.New("cumulative: TimeTableDisjunctive task duration must be non-negative")
		}
		if t.Duration == 0 || ctx.InitUpperBound(t.Demand) <= 0 {
			continue
		}
		active = append(active, t)
	}
	p.tasks = active
	return nil
}

func (p *TimeTableDisjunctive) initBoundsAndWatches(ctx *engine.InitContext) {
	ctx.WatchUpperBound(p.capacity)
	p.initCapUB = int64(ctx.InitUpperBound(p.capacity))

	n := len(p.tasks)
	p.initStartLB = make([]int64, n)
	p.initStartUB = make([]int64, n)
	p.initDemLB = make([]int64, n)
	p.est = make([]int64, n)
	p.lst = make([]int64, n)
	p.dem = make([]int64, n)

	p.constDemands = true
	p.hasSharedStarts = false
	var seenStarts map[engine.DomainID]struct{}
	if n > 1 {
		seenStarts = make(map[engine.DomainID]struct{}, n)
	}
	for i, t := range p.tasks {
		ctx.WatchBounds(t.Start)
		ctx.WatchLowerBound(t.Demand)
		if !t.Start.IsConst() && seenStarts != nil {
			if _, dup := seenStarts[t.Start.ID]; dup {
				p.hasSharedStarts = true
			} else {
				seenStarts[t.Start.ID] = struct{}{}
			}
		}
		if !t.Demand.IsConst() {
			p.constDemands = false
		}
		p.initStartLB[i] = int64(ctx.InitLowerBound(t.Start))
		p.initStartUB[i] = int64(ctx.InitUpperBound(t.Start))
		initDem := int64(ctx.InitLowerBound(t.Demand))
		p.initDemLB[i] = initDem
		p.dem[i] = initDem
	}
}

func (p *TimeTableDisjunctive) allocScratch() {
	n := len(p.tasks)
	p.wEst = make([]int64, n)
	p.wLst = make([]int64, n)
	p.wEct = make([]int64, n)
	p.wFreeDur = make([]int64, n)
	p.wFreeEct = make([]int64, n)
	p.wMoiA = make([]int64, n)
	p.wMoiB = make([]int64, n)
	p.wHasMP = make([]bool, n)

	p.mpTasks = make([]int, 0, n)
	p.scp = make([]taskTime, 0, n)
	p.ecp = make([]taskTime, 0, n)
	p.profile = make([]profileSeg, 0, 2*n+3)
	p.pushing = make([]ttdrCandidate, 0, n)
	p.pushed = make([]int32, 0, n)

	p.coverAll = make([]int32, 0, n)
	p.coverPool = make([]int32, 0, max(16, 4*n))
	p.segOff = make([]int, 0, max(8, 2*n))
	p.segLen = make([]int, 0, max(8, 2*n))
	p.segLo = make([]int64, 0, max(8, 2*n))
	p.segHi = make([]int64, 0, max(8, 2*n))
	p.segAcc = make([]int64, 0, max(8, 2*n))
	p.reqStamp = make([]uint32, n)
	p.reqLo = make([]int64, n)
	p.reqHi = make([]int64, n)
	p.reqDem = make([]int64, n)
	p.reqTasks = make([]int, 0, n)
	p.reasonBuf = make([]engine.Predicate, 0, 4*n+4)
}

// Propagate enforces non-negative capacity, checks single-task demands once,
// and runs TTDR on original coordinates (LB pushes) and time-mirrored
// coordinates s' = -s - dur (UB pushes).
func (p *TimeTableDisjunctive) Propagate(ctx *engine.PropagationContext) bool {
	if ctx.LowerBound(p.capacity) < 0 {
		if !p.post(ctx, varGE64(p.capacity, 0), nil) {
			return false
		}
	}
	if len(p.tasks) == 0 {
		return true
	}

	ubCap := int64(ctx.UpperBound(p.capacity))
	p.snapshotTasks(ctx)
	if !p.checkSingleTaskDemands(ctx, ubCap) {
		return false
	}
	ok, changed := p.runPass(ctx, ubCap, false)
	if !ok {
		return false
	}
	if !changed {
		return p.runMirroredReused(ctx, ubCap)
	}
	p.snapshotTasks(ctx)
	ok, _ = p.runPass(ctx, ubCap, true)
	return ok
}

func (p *TimeTableDisjunctive) snapshotTasks(ctx *engine.PropagationContext) {
	constDem := p.constDemands
	for i, t := range p.tasks {
		p.est[i] = int64(ctx.LowerBound(t.Start))
		p.lst[i] = int64(ctx.UpperBound(t.Start))
		if !constDem {
			p.dem[i] = int64(ctx.LowerBound(t.Demand))
		}
	}
}

// checkSingleTaskDemands enforces demand_i <= capacity for each active task.
func (p *TimeTableDisjunctive) checkSingleTaskDemands(ctx *engine.PropagationContext, ubCap int64) bool {
	lbCap := int64(ctx.LowerBound(p.capacity))
	for i, task := range p.tasks {
		dem := p.dem[i]
		if dem <= 0 {
			continue
		}
		if dem > ubCap {
			slack := dem - ubCap - 1
			buf := p.reasonBuf[:0]
			buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
			buf, _ = p.appendLiftedDemand(buf, i, slack)
			p.reasonBuf = buf
			return p.conflict(ctx, buf)
		}
		if dem > lbCap {
			buf := p.reasonBuf[:0]
			if !task.Demand.IsConst() && dem > p.initDemLB[i] {
				buf = append(buf, varGE64(task.Demand, dem))
			}
			p.reasonBuf = buf
			if !p.post(ctx, varGE64(p.capacity, dem), buf) {
				return false
			}
			lbCap = int64(ctx.LowerBound(p.capacity))
		}
	}
	return true
}

// runPass executes one TTDR pass in original coordinates (mirror == false,
// tightening lower bounds) or time-mirrored coordinates s' = -s - dur
// (mirror == true, tightening upper bounds), reporting whether it posted any
// bound tightening.
func (p *TimeTableDisjunctive) runPass(ctx *engine.PropagationContext, ubCap int64, mirror bool) (ok, changed bool) {
	nUnfixed, maxFreeDur, maxDem := p.preparePassCoords(mirror)
	ok, peakPosted := p.checkMandatoryProfile(ctx, ubCap, mirror)
	if !ok {
		return false, false
	}
	if nUnfixed < 2 {
		return true, peakPosted
	}
	ok, pushed := p.sweepCandidates(ctx, ubCap, maxFreeDur, maxDem, mirror)
	return ok, peakPosted || pushed
}

// runMirroredReused runs the mirrored UB pass directly from the unchanged
// forward snapshot and reversed mandatory-part profile, avoiding a redundant
// snapshot, endpoint sort, and profile rebuild when the forward pass posted
// nothing.
func (p *TimeTableDisjunctive) runMirroredReused(ctx *engine.PropagationContext, ubCap int64) bool {
	nUnfixed, maxFreeDur, maxDem := p.prepareMirroredReuse()
	if nUnfixed < 2 {
		return true
	}
	ok, _ := p.sweepCandidates(ctx, ubCap, maxFreeDur, maxDem, true)
	return ok
}

func (p *TimeTableDisjunctive) sweepCandidates(
	ctx *engine.PropagationContext,
	ubCap, maxFreeDur, maxDem int64,
	mirror bool,
) (ok, changed bool) {
	maxPushEct, minPushMoiB, hasPushing := p.selectPushingCandidates(ubCap, maxFreeDur, maxDem)
	if !hasPushing {
		return true, false
	}
	maxPushedDem, hasPushed := p.selectPushedCandidates(maxPushEct, minPushMoiB)
	if !hasPushed {
		return true, false
	}
	return p.sweepDisjunctivePairs(ctx, ubCap, maxPushedDem, mirror)
}

func (p *TimeTableDisjunctive) preparePassCoords(mirror bool) (nUnfixed int, maxFreeDur, maxDem int64) {
	p.mpTasks = p.mpTasks[:0]
	p.scp = p.scp[:0]
	p.ecp = p.ecp[:0]

	for i, t := range p.tasks {
		dem := p.dem[i]
		if dem <= 0 {
			p.wHasMP[i] = false
			p.wFreeDur[i] = 0
			continue
		}
		dur := int64(t.Duration)
		wEst, wLst := p.est[i], p.lst[i]
		if mirror {
			wEst, wLst = mirrorStart(wLst, dur), mirrorStart(wEst, dur)
		}
		wEct := wEst + dur
		p.wEst[i] = wEst
		p.wLst[i] = wLst
		p.wEct[i] = wEct

		if wLst < wEct {
			p.wHasMP[i] = true
			p.wFreeDur[i] = wLst - wEst
			p.wFreeEct[i] = wLst
			p.wMoiA[i] = wLst - 1
			p.wMoiB[i] = wEct
			p.mpTasks = append(p.mpTasks, i)
			p.scp = append(p.scp, taskTime{time: wLst, task: int32(i)})
			p.ecp = append(p.ecp, taskTime{time: wEct, task: int32(i)})
		} else {
			p.wHasMP[i] = false
			p.wFreeDur[i] = dur
			p.wFreeEct[i] = wEct
			p.wMoiA[i] = wEct - 1
			p.wMoiB[i] = wLst
		}

		if p.wFreeDur[i] > 0 {
			nUnfixed++
			if p.wFreeDur[i] > maxFreeDur {
				maxFreeDur = p.wFreeDur[i]
			}
			if dem > maxDem {
				maxDem = dem
			}
		}
	}
	return nUnfixed, maxFreeDur, maxDem
}

// prepareMirroredReuse populates mirrored working coordinates from the
// unchanged forward snapshot and reverses p.profile in place. When the profile
// is non-empty, scpDirty defers rebuilding p.scp until a mirrored push occurs.
func (p *TimeTableDisjunctive) prepareMirroredReuse() (nUnfixed int, maxFreeDur, maxDem int64) {
	for i, t := range p.tasks {
		dem := p.dem[i]
		if dem <= 0 {
			p.wHasMP[i] = false
			p.wFreeDur[i] = 0
			continue
		}
		dur := int64(t.Duration)
		wEst := mirrorStart(p.lst[i], dur)
		wLst := mirrorStart(p.est[i], dur)
		wEct := wEst + dur
		p.wEst[i] = wEst
		p.wLst[i] = wLst
		p.wEct[i] = wEct

		if wLst < wEct {
			p.wHasMP[i] = true
			p.wFreeDur[i] = wLst - wEst
			p.wFreeEct[i] = wLst
			p.wMoiA[i] = wLst - 1
			p.wMoiB[i] = wEct
		} else {
			p.wHasMP[i] = false
			p.wFreeDur[i] = dur
			p.wFreeEct[i] = wEct
			p.wMoiA[i] = wEct - 1
			p.wMoiB[i] = wLst
		}

		if p.wFreeDur[i] > 0 {
			nUnfixed++
			if p.wFreeDur[i] > maxFreeDur {
				maxFreeDur = p.wFreeDur[i]
			}
			if dem > maxDem {
				maxDem = dem
			}
		}
	}
	if len(p.profile) >= 3 {
		reverseProfile(p.profile)
		p.scpDirty = true
	}
	return nUnfixed, maxFreeDur, maxDem
}

func (p *TimeTableDisjunctive) checkMandatoryProfile(ctx *engine.PropagationContext, ubCap int64, mirror bool) (ok, changed bool) {
	p.scpDirty = false
	if len(p.mpTasks) == 0 {
		p.profile = p.profile[:0]
		return true, false
	}
	incrementalSortAsc(p.scp)
	incrementalSortAsc(p.ecp)
	maxHeight, peakTime := p.buildProfile()
	if maxHeight > ubCap {
		reason := p.buildOverloadReason(peakTime, ubCap, mirror)
		return p.conflict(ctx, reason), false
	}
	if maxHeight > int64(ctx.LowerBound(p.capacity)) {
		reason := p.buildPeakReason(peakTime, mirror)
		if !p.post(ctx, varGE64(p.capacity, maxHeight), reason) {
			return false, false
		}
		return true, true
	}
	return true, false
}

// selectPushingCandidates filters tasks whose mandatory overlapping interval
// can collide with another unfixed task under Propositions 6 & 7.
func (p *TimeTableDisjunctive) selectPushingCandidates(
	ubCap, maxFreeDur, maxDem int64,
) (maxPushEct, minPushMoiB int64, ok bool) {
	pushing := p.pushing[:0]
	maxPushEct = int64(math.MinInt64)
	minPushMoiB = int64(math.MaxInt64)
	for i := range p.tasks {
		dem := p.dem[i]
		freeDur := p.wFreeDur[i]
		if dem <= 0 || freeDur <= 0 {
			continue
		}
		moiA := p.wMoiA[i]
		moiB := p.wMoiB[i]
		if moiB-moiA+1 > maxFreeDur {
			continue
		}
		extOnly := p.wHasMP[i] || (moiB-moiA) <= freeDur
		var minCons int64
		if extOnly {
			minCons = min(ttdrHeightAt(p.profile, moiA), ttdrHeightAt(p.profile, moiB))
		} else {
			minCons = ttdrMinHeightInClosedInterval(p.profile, moiA, moiB)
		}
		if ubCap-dem-minCons < maxDem {
			pushing = append(pushing, ttdrCandidate{
				task:    int32(i),
				extOnly: extOnly,
				minCons: minCons,
			})
			if p.wFreeEct[i] > maxPushEct {
				maxPushEct = p.wFreeEct[i]
			}
			if moiB < minPushMoiB {
				minPushMoiB = moiB
			}
		}
	}
	p.pushing = pushing
	return maxPushEct, minPushMoiB, len(pushing) > 0
}

func (p *TimeTableDisjunctive) selectPushedCandidates(maxPushEct, minPushMoiB int64) (maxPushedDem int64, ok bool) {
	pushed := p.pushed[:0]
	for j := range p.tasks {
		demJ := p.dem[j]
		if demJ <= 0 || p.wFreeDur[j] <= 0 {
			continue
		}
		if p.wEst[j] < maxPushEct && minPushMoiB < p.wFreeEct[j] {
			pushed = append(pushed, int32(j))
			if demJ > maxPushedDem {
				maxPushedDem = demJ
			}
		}
	}
	p.pushed = pushed
	return maxPushedDem, len(pushed) > 0
}

// sweepDisjunctivePairs keeps the inner (pushing, pushed) loop flat and
// register-local for throughput while delegating explanation assembly and
// posting to postDisjunctivePush.
func (p *TimeTableDisjunctive) sweepDisjunctivePairs(
	ctx *engine.PropagationContext,
	ubCap, maxPushedDem int64,
	mirror bool,
) (ok, changed bool) {
	shared := p.hasSharedStarts
	pushing := p.pushing
	pushed := p.pushed
	dem := p.dem
	wEst := p.wEst
	wFreeEct := p.wFreeEct
	wMoiA := p.wMoiA
	wMoiB := p.wMoiB

	for _, cand := range pushing {
		i := int(cand.task)
		gap := ubCap - dem[i] - cand.minCons
		if gap >= maxPushedDem {
			continue
		}
		moiA := wMoiA[i]
		moiB := wMoiB[i]
		pushBound := wFreeEct[i]

		for _, j32 := range pushed {
			j := int(j32)
			if j == i || dem[j] <= gap {
				continue
			}
			wEstJ := wEst[j]
			if shared {
				if mirror {
					wEstJ = mirrorStart(int64(ctx.UpperBound(p.tasks[j].Start)), int64(p.tasks[j].Duration))
				} else {
					wEstJ = int64(ctx.LowerBound(p.tasks[j].Start))
				}
			}
			if wEstJ > moiA || wFreeEct[j] <= moiB {
				continue
			}
			if !p.postDisjunctivePush(ctx, i, j, moiA, moiB, pushBound, cand.extOnly, ubCap, mirror) {
				return false, changed
			}
			changed = true
		}
	}
	return true, changed
}

func (p *TimeTableDisjunctive) postDisjunctivePush(
	ctx *engine.PropagationContext,
	i, j int,
	moiA, moiB, pushBound int64,
	extOnly bool,
	ubCap int64,
	mirror bool,
) bool {
	if p.scpDirty {
		p.ensureMirroredSCP()
	}
	reason := p.buildPushReason(i, j, moiA, moiB, extOnly, ubCap, mirror)
	if !p.post(ctx, p.wStartGE(j, pushBound, mirror), reason) {
		return false
	}
	if mirror {
		p.wEst[j] = mirrorStart(int64(ctx.UpperBound(p.tasks[j].Start)), int64(p.tasks[j].Duration))
	} else {
		p.wEst[j] = int64(ctx.LowerBound(p.tasks[j].Start))
	}
	return true
}

// ensureMirroredSCP rebuilds p.scp in ascending mirrored MP-start order from
// the frozen working snapshot before mirrored explanation construction.
func (p *TimeTableDisjunctive) ensureMirroredSCP() {
	scp := p.scp[:0]
	for i := range p.tasks {
		if p.wHasMP[i] {
			scp = append(scp, taskTime{time: p.wLst[i], task: int32(i)})
		}
	}
	incrementalSortAsc(scp)
	p.scp = scp
	p.scpDirty = false
}

// reverseProfile reflects a sentinel-framed profile in place across time 0 so
// each half-open segment [t0, t1) of height h becomes [-t1, -t0) of height h.
func reverseProfile(prof []profileSeg) {
	endIdx := len(prof) - 2
	for l, r := 1, endIdx; l <= r; l, r = l+1, r-1 {
		prof[l].start, prof[r].start = -prof[r].start, -prof[l].start
	}
	for l, r := 1, endIdx-1; l < r; l, r = l+1, r-1 {
		prof[l].height, prof[r].height = prof[r].height, prof[l].height
	}
}

// buildProfile merges sorted p.scp and p.ecp into sentinel-framed p.profile,
// preserving every mandatory-part boundary split so every task covering a
// segment's start covers the entire half-open segment.
func (p *TimeTableDisjunctive) buildProfile() (maxHeight, peakTime int64) {
	prof := p.profile[:0]
	prof = append(prof, profileSeg{start: math.MinInt64, height: 0})

	scp, ecp := p.scp, p.ecp
	si, ei := 0, 0
	ns, ne := len(scp), len(ecp)
	var curHeight int64
	prevZero := true

	for si < ns || ei < ne {
		var t int64
		if ei >= ne || (si < ns && scp[si].time < ecp[ei].time) {
			t = scp[si].time
		} else {
			t = ecp[ei].time
		}
		for si < ns && scp[si].time == t {
			curHeight += p.dem[scp[si].task]
			si++
		}
		for ei < ne && ecp[ei].time == t {
			curHeight -= p.dem[ecp[ei].task]
			ei++
		}
		if curHeight > maxHeight {
			maxHeight = curHeight
			peakTime = t
		}
		if curHeight > 0 {
			prof = append(prof, profileSeg{start: t, height: curHeight})
			prevZero = false
		} else if !prevZero {
			prof = append(prof, profileSeg{start: t, height: 0})
			prevZero = true
		}
	}

	prof = append(prof, profileSeg{start: math.MaxInt64, height: 0})
	p.profile = prof
	return maxHeight, peakTime
}

func (p *TimeTableDisjunctive) buildOverloadReason(t, ubCap int64, mirror bool) []engine.Predicate {
	cover, sumDem := p.collectPointCover(excludeNone, excludeNone, t, ubCap, mirror)
	slack := sumDem - ubCap - 1

	buf := p.reasonBuf[:0]
	buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
	for _, k32 := range cover {
		k := int(k32)
		buf = p.appendWStartLE(buf, k, t, mirror)
		buf = p.appendWStartGE(buf, k, t+1-int64(p.tasks[k].Duration), mirror)
		buf, slack = p.appendLiftedDemand(buf, k, slack)
	}
	p.reasonBuf = buf
	return buf
}

func (p *TimeTableDisjunctive) buildPeakReason(peakTime int64, mirror bool) []engine.Predicate {
	buf := p.reasonBuf[:0]
	for _, entry := range p.scp {
		if entry.time > peakTime {
			break
		}
		k := int(entry.task)
		if peakTime < p.wEct[k] {
			buf = p.appendWStartLE(buf, k, peakTime, mirror)
			buf = p.appendWStartGE(buf, k, peakTime+1-int64(p.tasks[k].Duration), mirror)
			buf, _ = p.appendLiftedDemand(buf, k, 0)
		}
	}
	p.reasonBuf = buf
	return buf
}

// buildPushReason builds a lifted explanation for [wStart_j >= moiA + 1]
// (or its mirrored equivalent). Slack lifting is strictly partitioned:
// global excess (minAcc + dem_i + dem_j - ubCap - 1) is spent first on
// capacity, dem_i, and dem_j; each required point/segment then lifts its own
// covering task demands strictly from its remaining local slack, and shared
// covering tasks merge to their tightest required start window and demand.
func (p *TimeTableDisjunctive) buildPushReason(
	i, j int,
	moiA, moiB int64,
	extOnly bool,
	ubCap int64,
	mirror bool,
) []engine.Predicate {
	minAcc := p.collectRequiredCovers(i, j, moiA, moiB, extOnly, ubCap-p.dem[i]-p.dem[j], mirror)
	capBound, demI, demJ := p.liftPairAndCapacity(i, j, ubCap, minAcc)
	if len(p.segOff) > 0 {
		p.mergeCoveringRequirements(capBound - demI - demJ)
	}
	return p.emitPushReason(i, j, moiA, moiB, capBound, demI, demJ, mirror)
}

func (p *TimeTableDisjunctive) collectRequiredCovers(
	i, j int,
	moiA, moiB int64,
	extOnly bool,
	threshold int64,
	mirror bool,
) int64 {
	p.coverPool = p.coverPool[:0]
	p.segOff = p.segOff[:0]
	p.segLen = p.segLen[:0]
	p.segLo = p.segLo[:0]
	p.segHi = p.segHi[:0]
	p.segAcc = p.segAcc[:0]

	if threshold < 0 {
		return 0
	}
	minAcc := int64(math.MaxInt64)
	if extOnly {
		if acc := p.recordSegCover(i, j, moiA, moiA, moiA+1, threshold, mirror); acc < minAcc {
			minAcc = acc
		}
		if acc := p.recordSegCover(i, j, moiB, moiB, moiB+1, threshold, mirror); acc < minAcc {
			minAcc = acc
		}
		return minAcc
	}
	prof := p.profile
	endIdx := len(prof) - 2
	for k := firstSegEndingAfter(prof, moiA); k < endIdx && prof[k].start <= moiB; k++ {
		lo := max(prof[k].start, moiA)
		hi := min(prof[k+1].start, moiB+1)
		if acc := p.recordSegCover(i, j, lo, lo, hi, threshold, mirror); acc < minAcc {
			minAcc = acc
		}
	}
	return minAcc
}

func (p *TimeTableDisjunctive) liftPairAndCapacity(
	i, j int,
	ubCap, minAcc int64,
) (capBound, demI, demJ int64) {
	globalSlack := minAcc + p.dem[i] + p.dem[j] - ubCap - 1
	capBound = ubCap
	if !p.capacity.IsConst() && globalSlack > 0 && p.initCapUB > capBound {
		relax := min(globalSlack, p.initCapUB-capBound)
		capBound += relax
		globalSlack -= relax
	}
	demI, relaxedI := p.liftDemandVal(i, globalSlack)
	globalSlack -= relaxedI
	demJ, _ = p.liftDemandVal(j, globalSlack)
	return capBound, demI, demJ
}

func (p *TimeTableDisjunctive) mergeCoveringRequirements(effThreshold int64) {
	p.reqGen++
	if p.reqGen == 0 {
		clear(p.reqStamp)
		p.reqGen = 1
	}
	gen := p.reqGen
	reqTasks := p.reqTasks[:0]

	for s := range p.segOff {
		localSlack := p.segAcc[s] - effThreshold - 1
		lo := p.segLo[s]
		hi := p.segHi[s]
		off := p.segOff[s]
		cover := p.coverPool[off : off+p.segLen[s]]
		for _, k32 := range cover {
			k := int(k32)
			liftedDem, relax := p.liftDemandVal(k, localSlack)
			localSlack -= relax
			if p.reqStamp[k] != gen {
				p.reqStamp[k] = gen
				p.reqLo[k] = lo
				p.reqHi[k] = hi
				p.reqDem[k] = liftedDem
				reqTasks = append(reqTasks, k)
			} else {
				if lo < p.reqLo[k] {
					p.reqLo[k] = lo
				}
				if hi > p.reqHi[k] {
					p.reqHi[k] = hi
				}
				if liftedDem > p.reqDem[k] {
					p.reqDem[k] = liftedDem
				}
			}
		}
	}
	p.reqTasks = reqTasks
}

func (p *TimeTableDisjunctive) emitPushReason(
	i, j int,
	moiA, moiB, capBound, demI, demJ int64,
	mirror bool,
) []engine.Predicate {
	buf := p.reasonBuf[:0]
	buf = p.appendWStartGE(buf, j, moiB-int64(p.tasks[j].Duration)+1, mirror)
	buf = p.appendWStartGE(buf, i, moiA-int64(p.tasks[i].Duration)+1, mirror)
	buf = p.appendWStartLE(buf, i, moiB, mirror)
	if !p.capacity.IsConst() && capBound < p.initCapUB {
		buf = append(buf, varLE64(p.capacity, capBound))
	}
	if !p.tasks[i].Demand.IsConst() && demI > p.initDemLB[i] {
		buf = append(buf, varGE64(p.tasks[i].Demand, demI))
	}
	if !p.tasks[j].Demand.IsConst() && demJ > p.initDemLB[j] {
		buf = append(buf, varGE64(p.tasks[j].Demand, demJ))
	}
	if len(p.segOff) > 0 {
		for _, k := range p.reqTasks {
			buf = p.appendWStartLE(buf, k, p.reqLo[k], mirror)
			buf = p.appendWStartGE(buf, k, p.reqHi[k]-int64(p.tasks[k].Duration), mirror)
			if !p.tasks[k].Demand.IsConst() && p.reqDem[k] > p.initDemLB[k] {
				buf = append(buf, varGE64(p.tasks[k].Demand, p.reqDem[k]))
			}
		}
	}
	p.reasonBuf = buf
	return buf
}

// recordSegCover selects a minimal covering subset at sampleTime (valid for
// all of [lo, hi)), appends it to p.coverPool, and records the segment metadata.
func (p *TimeTableDisjunctive) recordSegCover(
	exA, exB int,
	sampleTime, lo, hi, threshold int64,
	mirror bool,
) int64 {
	cover, acc := p.collectPointCover(exA, exB, sampleTime, threshold, mirror)
	p.segOff = append(p.segOff, len(p.coverPool))
	p.segLen = append(p.segLen, len(cover))
	p.segLo = append(p.segLo, lo)
	p.segHi = append(p.segHi, hi)
	p.segAcc = append(p.segAcc, acc)
	p.coverPool = append(p.coverPool, cover...)
	return acc
}

// collectPointCover gathers a minimal subset of mandatory-part tasks covering
// time t (excluding exA and exB) whose demands strictly exceed threshold,
// preferring root-entailed mandatory parts first and higher demands next.
func (p *TimeTableDisjunctive) collectPointCover(
	exA, exB int,
	t, threshold int64,
	mirror bool,
) ([]int32, int64) {
	all := p.coverAll[:0]
	for _, entry := range p.scp {
		if entry.time > t {
			break
		}
		k := int(entry.task)
		if k == exA || k == exB {
			continue
		}
		if t < p.wEct[k] {
			all = append(all, entry.task)
		}
	}
	p.ttdrSortCover(all, mirror)
	var acc int64
	keep := 0
	for _, k32 := range all {
		keep++
		acc += p.dem[k32]
		if acc > threshold {
			break
		}
	}
	p.coverAll = all
	return all[:keep], acc
}

// ttdrSortCover orders covering task indices so root-entailed mandatory parts
// come first, then higher demand, then smaller task index. Insertion sort is
// kept for len <= 32 to avoid indirect comparator overhead on small covers.
func (p *TimeTableDisjunctive) ttdrSortCover(tasks []int32, mirror bool) {
	if len(tasks) <= 1 {
		return
	}
	if len(tasks) > 32 {
		slices.SortFunc(tasks, func(a, b int32) int {
			aRoot := p.isRootEntailedWMP(int(a), mirror)
			bRoot := p.isRootEntailedWMP(int(b), mirror)
			if aRoot != bRoot {
				if aRoot {
					return -1
				}
				return 1
			}
			if c := cmp.Compare(p.dem[b], p.dem[a]); c != 0 {
				return c
			}
			return cmp.Compare(a, b)
		})
		return
	}
	for i := 1; i < len(tasks); i++ {
		key := tasks[i]
		keyRoot := p.isRootEntailedWMP(int(key), mirror)
		keyDem := p.dem[key]
		j := i - 1
		for j >= 0 {
			cur := tasks[j]
			curRoot := p.isRootEntailedWMP(int(cur), mirror)
			if curRoot && !keyRoot {
				break
			}
			if curRoot == keyRoot {
				curDem := p.dem[cur]
				if curDem > keyDem || (curDem == keyDem && cur < key) {
					break
				}
			}
			tasks[j+1] = cur
			j--
		}
		tasks[j+1] = key
	}
}

func (p *TimeTableDisjunctive) isRootEntailedWMP(k int, mirror bool) bool {
	if p.dem[k] != p.initDemLB[k] {
		return false
	}
	return p.wLst[k] == p.initWLst(k, mirror) &&
		p.wEct[k] == p.initWEst(k, mirror)+int64(p.tasks[k].Duration)
}

func (p *TimeTableDisjunctive) liftDemandVal(idx int, slack int64) (lifted, relaxed int64) {
	lifted = p.dem[idx]
	if p.tasks[idx].Demand.IsConst() || slack <= 0 {
		return lifted, 0
	}
	initLB := p.initDemLB[idx]
	if lifted <= initLB {
		return lifted, 0
	}
	// Keep lifted demand >= 1 so the task remains strictly contributing.
	maxRelax := min(lifted-initLB, lifted-1)
	relaxed = min(slack, maxRelax)
	return lifted - relaxed, relaxed
}

func (p *TimeTableDisjunctive) appendLiftedCapacity(
	buf []engine.Predicate,
	ubCap, slack int64,
) ([]engine.Predicate, int64) {
	if p.capacity.IsConst() {
		return buf, slack
	}
	capBound := ubCap
	if slack > 0 && p.initCapUB > ubCap {
		relax := min(slack, p.initCapUB-ubCap)
		capBound += relax
		slack -= relax
	}
	if capBound < p.initCapUB {
		buf = append(buf, varLE64(p.capacity, capBound))
	}
	return buf, slack
}

func (p *TimeTableDisjunctive) appendLiftedDemand(
	buf []engine.Predicate,
	idx int,
	slack int64,
) ([]engine.Predicate, int64) {
	lifted, relaxed := p.liftDemandVal(idx, slack)
	if !p.tasks[idx].Demand.IsConst() && lifted > p.initDemLB[idx] {
		buf = append(buf, varGE64(p.tasks[idx].Demand, lifted))
	}
	return buf, slack - relaxed
}

// mirrorStart applies the self-inverse time-mirroring map s' = -s - dur
// in int64 to avoid int32 boundary overflow.
func mirrorStart(coord, dur int64) int64 {
	return -coord - dur
}

func (p *TimeTableDisjunctive) initWEst(k int, mirror bool) int64 {
	if mirror {
		return mirrorStart(p.initStartUB[k], int64(p.tasks[k].Duration))
	}
	return p.initStartLB[k]
}

func (p *TimeTableDisjunctive) initWLst(k int, mirror bool) int64 {
	if mirror {
		return mirrorStart(p.initStartLB[k], int64(p.tasks[k].Duration))
	}
	return p.initStartUB[k]
}

func (p *TimeTableDisjunctive) wStartGE(k int, bound int64, mirror bool) engine.Predicate {
	if mirror {
		return varLE64(p.tasks[k].Start, mirrorStart(bound, int64(p.tasks[k].Duration)))
	}
	return varGE64(p.tasks[k].Start, bound)
}

func (p *TimeTableDisjunctive) wStartLE(k int, bound int64, mirror bool) engine.Predicate {
	if mirror {
		return varGE64(p.tasks[k].Start, mirrorStart(bound, int64(p.tasks[k].Duration)))
	}
	return varLE64(p.tasks[k].Start, bound)
}

// appendWStartGE appends [wStart_k >= bound] translated back to original
// coordinates, omitting the predicate when already implied by initial domains.
func (p *TimeTableDisjunctive) appendWStartGE(
	buf []engine.Predicate,
	k int,
	bound int64,
	mirror bool,
) []engine.Predicate {
	if bound > p.initWEst(k, mirror) {
		return append(buf, p.wStartGE(k, bound, mirror))
	}
	return buf
}

// appendWStartLE appends [wStart_k <= bound] translated back to original
// coordinates, omitting the predicate when already implied by initial domains.
func (p *TimeTableDisjunctive) appendWStartLE(
	buf []engine.Predicate,
	k int,
	bound int64,
	mirror bool,
) []engine.Predicate {
	if bound < p.initWLst(k, mirror) {
		return append(buf, p.wStartLE(k, bound, mirror))
	}
	return buf
}

func ttdrHeightAt(prof []profileSeg, t int64) int64 {
	if len(prof) < 3 {
		return 0
	}
	if t < prof[1].start || t >= prof[len(prof)-2].start {
		return 0
	}
	return prof[firstSegEndingAfter(prof, t)].height
}

func ttdrMinHeightInClosedInterval(prof []profileSeg, a, b int64) int64 {
	if len(prof) < 3 {
		return 0
	}
	endIdx := len(prof) - 2
	if a < prof[1].start || b >= prof[endIdx].start {
		return 0
	}
	k := firstSegEndingAfter(prof, a)
	minH := prof[k].height
	if minH == 0 {
		return 0
	}
	for k++; k < endIdx && prof[k].start <= b; k++ {
		if prof[k].height < minH {
			minH = prof[k].height
			if minH == 0 {
				return 0
			}
		}
	}
	return minH
}

func (p *TimeTableDisjunctive) post(ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) bool {
	if p.debug != nil && p.debug.checkPost != nil {
		p.debug.checkPost(p, ctx, pred, reason)
	}
	return ctx.Post(pred, reason)
}

func (p *TimeTableDisjunctive) conflict(ctx *engine.PropagationContext, reason []engine.Predicate) bool {
	if p.debug != nil && p.debug.checkConflict != nil {
		p.debug.checkConflict(p, ctx, reason)
	}
	return ctx.Conflict(reason)
}
