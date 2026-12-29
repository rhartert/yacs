package cumulative

import (
	"cmp"
	"errors"
	"math"
	"slices"

	"github.com/rhartert/yacs/engine"
)

// TimeTableEdgeFinding enforces the global cumulative constraint
//
//	∀ t ∈ Z: Σ_{i : start_i <= t < start_i + dur_i} demand_i <= capacity
//
// using Vilím's timetable edge-finding algorithm (O(n²) per propagation pass):
//
//   - Each call runs a forward lower-bound pass followed by a time-mirrored
//     upper-bound pass (s' = -s - dur).
//   - A single linear 4-way merge computes prefix mandatory-part energies so
//     mandatory energy over any window [windowMin, windowMax) is O(1).
//   - For each window [windowMin, windowMax) anchored at a task's earliest
//     start and latest end, fully contained tasks contribute their full energy,
//     partially overlapping tasks contribute their guaranteed minimum in-window
//     energy, and the task maximizing extra left-shifted energy is checked for
//     overload and edge-finding tightening.
//   - Explanations come from the frozen pass snapshot with zero double-counting,
//     lifted to the window endpoints, and minimized using the window's energy
//     excess to omit redundant contributors and relax capacity/demand bounds.
type TimeTableEdgeFinding struct {
	tasks    []Task
	capacity engine.IntVar

	// Immutable root bounds used to omit root-entailed predicates and bound
	// capacity/demand relaxation during explanation minimization.
	initStartLB []int64
	initStartUB []int64
	initDemLB   []int64
	initCapUB   int64

	// Persistent nearly-sorted endpoint orders for forward (0) and mirrored (1) passes.
	passSort [2]ttefPassSort

	// Frozen per-pass snapshot so mandatory energy and explanations stay
	// consistent even as start bounds tighten on ctx mid-pass.
	wEst         []int64
	wLst         []int64
	wEarliestEnd []int64
	wLatestEnd   []int64
	dur          []int64
	dem          []int64
	freeDur      []int64
	freeEnergy   []int64
	hasMP        []bool

	// Prefix mandatory-part energies up to each task's wEst and wLatestEnd.
	mpEnergyBeforeStartMin []int64
	mpEnergyBeforeEndMax   []int64

	// Reusable per-pass scratch buffers (zero steady-state allocations).
	includedBuf  []int32
	partialBuf   []int32
	inWindowMark []uint32
	windowGen    uint32
	contribBuf   []ttefContrib
	reasonBuf    []engine.Predicate

	debug *ttefDebug // nil in production; set only by tests
}

type ttefPassSort struct {
	byStartMin []taskTime // ascending wEst
	byEndMax   []taskTime // descending wLatestEnd
	scp        []taskTime // ascending wLst
	ecp        []taskTime // ascending wEarliestEnd
}

type ttefContrib struct {
	task         int32
	rootEntailed bool
	contrib      int64
	lb           int64
	ub           int64
	ovLen        int64
}

// ttefDebug holds optional test-only hooks checking explanation soundness.
type ttefDebug struct {
	checkPost     func(p *TimeTableEdgeFinding, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate)
	checkConflict func(p *TimeTableEdgeFinding, ctx *engine.PropagationContext, reason []engine.Predicate)
}

// NewTimeTableEdgeFinding creates a timetable edge-finding propagator over a copy of tasks.
func NewTimeTableEdgeFinding(tasks []Task, capacity engine.IntVar) *TimeTableEdgeFinding {
	cp := make([]Task, len(tasks))
	copy(cp, tasks)
	return &TimeTableEdgeFinding{
		tasks:    cp,
		capacity: capacity,
	}
}

// Priority returns engine.PriorityGlobal + 1 so TimeTableGHS drains first.
func (p *TimeTableEdgeFinding) Priority() int {
	return engine.PriorityGlobal + 1
}

// Init validates task durations, drops inert tasks, registers watches, and
// allocates reusable buffers.
func (p *TimeTableEdgeFinding) Init(ctx *engine.InitContext) error {
	if err := p.filterActiveTasks(ctx); err != nil {
		return err
	}
	p.initBoundsAndWatches(ctx)
	p.initPassSorts()
	p.allocScratch()
	return nil
}

func (p *TimeTableEdgeFinding) filterActiveTasks(ctx *engine.InitContext) error {
	active := p.tasks[:0]
	for _, t := range p.tasks {
		if t.Duration < 0 {
			return errors.New("cumulative: TimeTableEdgeFinding task duration must be non-negative")
		}
		if t.Duration == 0 || ctx.InitUpperBound(t.Demand) <= 0 {
			continue
		}
		active = append(active, t)
	}
	p.tasks = active
	return nil
}

func (p *TimeTableEdgeFinding) initBoundsAndWatches(ctx *engine.InitContext) {
	ctx.WatchUpperBound(p.capacity)
	p.initCapUB = int64(ctx.InitUpperBound(p.capacity))

	n := len(p.tasks)
	p.initStartLB = make([]int64, n)
	p.initStartUB = make([]int64, n)
	p.initDemLB = make([]int64, n)
	p.dur = make([]int64, n)

	for i, t := range p.tasks {
		ctx.WatchBounds(t.Start)
		ctx.WatchLowerBound(t.Demand)
		p.initStartLB[i] = int64(ctx.InitLowerBound(t.Start))
		p.initStartUB[i] = int64(ctx.InitUpperBound(t.Start))
		p.initDemLB[i] = int64(ctx.InitLowerBound(t.Demand))
		p.dur[i] = int64(t.Duration)
	}
}

func (p *TimeTableEdgeFinding) initPassSorts() {
	n := len(p.tasks)
	for side := range 2 {
		ps := &p.passSort[side]
		ps.byStartMin = make([]taskTime, n)
		ps.byEndMax = make([]taskTime, n)
		ps.scp = make([]taskTime, n)
		ps.ecp = make([]taskTime, n)
		mirror := side == 1
		for i := range n {
			est := p.initWEst(i, mirror)
			lst := p.initWLst(i, mirror)
			d := p.dur[i]
			ps.byStartMin[i] = taskTime{time: est, task: int32(i)}
			ps.byEndMax[i] = taskTime{time: lst + d, task: int32(i)}
			ps.scp[i] = taskTime{time: lst, task: int32(i)}
			ps.ecp[i] = taskTime{time: est + d, task: int32(i)}
		}
		slices.SortFunc(ps.byStartMin, cmpTaskTimeAsc)
		slices.SortFunc(ps.byEndMax, cmpTaskTimeDesc)
		slices.SortFunc(ps.scp, cmpTaskTimeAsc)
		slices.SortFunc(ps.ecp, cmpTaskTimeAsc)
	}
}

func (p *TimeTableEdgeFinding) allocScratch() {
	n := len(p.tasks)
	p.wEst = make([]int64, n)
	p.wLst = make([]int64, n)
	p.wEarliestEnd = make([]int64, n)
	p.wLatestEnd = make([]int64, n)
	p.dem = make([]int64, n)
	p.freeDur = make([]int64, n)
	p.freeEnergy = make([]int64, n)
	p.hasMP = make([]bool, n)
	p.mpEnergyBeforeStartMin = make([]int64, n)
	p.mpEnergyBeforeEndMax = make([]int64, n)
	p.includedBuf = make([]int32, 0, n)
	p.partialBuf = make([]int32, 0, n)
	p.inWindowMark = make([]uint32, n)
	p.contribBuf = make([]ttefContrib, 0, n)
	p.reasonBuf = make([]engine.Predicate, 0, 3*n+3)
}

// Propagate enforces non-negative capacity, checks single-task demands once,
// and runs the forward lower-bound pass followed by the mirrored upper-bound pass.
func (p *TimeTableEdgeFinding) Propagate(ctx *engine.PropagationContext) bool {
	if ctx.LowerBound(p.capacity) < 0 {
		if !p.post(ctx, varGE64(p.capacity, 0), nil) {
			return false
		}
	}
	if len(p.tasks) == 0 {
		return true
	}

	ubCap := int64(ctx.UpperBound(p.capacity))
	if !p.checkSingleTaskDemands(ctx, ubCap) {
		return false
	}
	if !p.runPass(ctx, ubCap, false) {
		return false
	}
	return p.runPass(ctx, ubCap, true)
}

// checkSingleTaskDemands enforces demand_i <= capacity for each active task.
func (p *TimeTableEdgeFinding) checkSingleTaskDemands(ctx *engine.PropagationContext, ubCap int64) bool {
	lbCap := int64(ctx.LowerBound(p.capacity))
	for i, t := range p.tasks {
		d := int64(ctx.LowerBound(t.Demand))
		if d <= 0 {
			continue
		}
		if d > ubCap {
			slack := d - ubCap - 1
			buf := p.reasonBuf[:0]
			buf, slack = p.appendLiftedCapacity(buf, ubCap, 1, slack)
			buf, _ = p.appendLiftedDemand(buf, i, d, 1, slack)
			p.reasonBuf = buf
			return p.conflict(ctx, buf)
		}
		if d > lbCap {
			buf := p.reasonBuf[:0]
			buf, _ = p.appendLiftedDemand(buf, i, d, 1, 0)
			p.reasonBuf = buf
			if !p.post(ctx, varGE64(p.capacity, d), buf) {
				return false
			}
			lbCap = int64(ctx.LowerBound(p.capacity))
		}
	}
	return true
}

func (p *TimeTableEdgeFinding) runPass(ctx *engine.PropagationContext, ubCap int64, mirror bool) bool {
	canOverload, hasAnyMP := p.snapshotPass(ctx, ubCap, mirror)
	if !canOverload {
		return true
	}
	p.buildMandatoryEnergyPrefix(mirror, hasAnyMP)
	return p.sweepEndWindows(ctx, ubCap, mirror, hasAnyMP)
}

// snapshotPass fills the frozen working coordinates and free-part energies for
// one pass direction. Checking once that totalEnergy = Σ dur_i * dem_i fits in
// int64 guarantees every prefix, window, and contributor energy sum fits in
// int64 without per-step overflow checks.
func (p *TimeTableEdgeFinding) snapshotPass(
	ctx *engine.PropagationContext,
	ubCap int64,
	mirror bool,
) (canOverload, hasAnyMP bool) {
	activeCount := 0
	var totalDem, totalEnergy int64

	for i, t := range p.tasks {
		d := p.dur[i]
		lb := int64(ctx.LowerBound(t.Start))
		ub := int64(ctx.UpperBound(t.Start))
		est, lst := lb, ub
		if mirror {
			est, lst = -ub-d, -lb-d
		}
		earliestEnd := est + d
		latestEnd := lst + d
		dem := max(0, int64(ctx.LowerBound(t.Demand)))

		p.wEst[i] = est
		p.wLst[i] = lst
		p.wEarliestEnd[i] = earliestEnd
		p.wLatestEnd[i] = latestEnd
		p.dem[i] = dem

		if dem == 0 {
			p.hasMP[i] = false
			p.freeDur[i] = 0
			p.freeEnergy[i] = 0
			continue
		}

		// d and dem are non-negative int32 values, so d*dem never overflows int64.
		taskEnergy := d * dem
		if totalEnergy > math.MaxInt64-taskEnergy {
			return false, false
		}
		totalEnergy += taskEnergy
		totalDem += dem
		activeCount++

		freeD := d
		if lst < earliestEnd {
			p.hasMP[i] = true
			hasAnyMP = true
			freeD = lst - est
		} else {
			p.hasMP[i] = false
		}
		p.freeDur[i] = freeD
		p.freeEnergy[i] = freeD * dem
	}

	return activeCount >= 2 && totalDem > ubCap, hasAnyMP
}

func (p *TimeTableEdgeFinding) buildMandatoryEnergyPrefix(mirror, hasAnyMP bool) {
	side := 0
	if mirror {
		side = 1
	}
	ps := &p.passSort[side]
	p.sortWindowEndpoints(ps)
	if !hasAnyMP {
		clear(p.mpEnergyBeforeStartMin)
		clear(p.mpEnergyBeforeEndMax)
		return
	}
	p.sortMandatoryEndpoints(ps)
	p.sweepMandatoryEnergy(ps)
}

func (p *TimeTableEdgeFinding) sortWindowEndpoints(ps *ttefPassSort) {
	for i := range ps.byStartMin {
		ps.byStartMin[i].time = p.wEst[ps.byStartMin[i].task]
	}
	for i := range ps.byEndMax {
		ps.byEndMax[i].time = p.wLatestEnd[ps.byEndMax[i].task]
	}
	incrementalSortAsc(ps.byStartMin)
	incrementalSortDesc(ps.byEndMax)
}

func (p *TimeTableEdgeFinding) sortMandatoryEndpoints(ps *ttefPassSort) {
	for i := range ps.scp {
		ps.scp[i].time = p.wLst[ps.scp[i].task]
	}
	for i := range ps.ecp {
		ps.ecp[i].time = p.wEarliestEnd[ps.ecp[i].task]
	}
	incrementalSortAsc(ps.scp)
	incrementalSortAsc(ps.ecp)
}

// sweepMandatoryEnergy runs a single O(n) 4-way merge over scp, ecp, byStartMin,
// and reversed byEndMax so mpEnergy(windowMin, windowMax) is an O(1) subtraction.
func (p *TimeTableEdgeFinding) sweepMandatoryEnergy(ps *ttefPassSort) {
	n := len(p.tasks)
	si, ei, bi := 0, 0, 0
	di := n - 1 // walk byEndMax in reverse for ascending wLatestEnd

	var curHeight, curEnergy, lastTime int64
	haveTime := false

	for si < n || ei < n || bi < n || di >= 0 {
		t := nextEventTime(ps, si, ei, bi, di, n)
		if haveTime && curHeight > 0 && t > lastTime {
			curEnergy += curHeight * (t - lastTime)
		}
		lastTime = t
		haveTime = true

		for bi < n && ps.byStartMin[bi].time == t {
			p.mpEnergyBeforeStartMin[ps.byStartMin[bi].task] = curEnergy
			bi++
		}
		for di >= 0 && ps.byEndMax[di].time == t {
			p.mpEnergyBeforeEndMax[ps.byEndMax[di].task] = curEnergy
			di--
		}
		for si < n && ps.scp[si].time == t {
			task := int(ps.scp[si].task)
			if p.hasMP[task] {
				curHeight += p.dem[task]
			}
			si++
		}
		for ei < n && ps.ecp[ei].time == t {
			task := int(ps.ecp[ei].task)
			if p.hasMP[task] {
				curHeight -= p.dem[task]
			}
			ei++
		}
	}
}

func nextEventTime(ps *ttefPassSort, si, ei, bi, di, n int) int64 {
	t := int64(math.MaxInt64)
	if si < n {
		t = min(t, ps.scp[si].time)
	}
	if ei < n {
		t = min(t, ps.ecp[ei].time)
	}
	if bi < n {
		t = min(t, ps.byStartMin[bi].time)
	}
	if di >= 0 {
		t = min(t, ps.byEndMax[di].time)
	}
	return t
}

func (p *TimeTableEdgeFinding) sweepEndWindows(
	ctx *engine.PropagationContext,
	ubCap int64,
	mirror, hasAnyMP bool,
) bool {
	side := 0
	if mirror {
		side = 1
	}
	byEndMax := p.passSort[side].byEndMax

	var prevWindowMax int64
	hasPrev := false
	for _, entry := range byEndMax {
		endTask := int(entry.task)
		if p.dem[endTask] == 0 || p.freeEnergy[endTask] == 0 {
			continue
		}
		windowMax := p.wLatestEnd[endTask]
		if hasPrev && windowMax == prevWindowMax {
			continue
		}
		hasPrev = true
		prevWindowMax = windowMax

		if !p.sweepStartWindows(ctx, endTask, windowMax, ubCap, mirror, hasAnyMP) {
			return false
		}
	}
	return true
}

// sweepStartWindows walks windowMin downward for a fixed windowMax. Task
// batching, partial-overlap tracking, and the energy balance check stay in
// local registers here (O(n²) hot loop), delegating cold conflict/push paths
// to reportWindowOverload and tryPushMaxTask.
func (p *TimeTableEdgeFinding) sweepStartWindows(
	ctx *engine.PropagationContext,
	endTask int,
	windowMax, ubCap int64,
	mirror, hasAnyMP bool,
) bool {
	side := 0
	if mirror {
		side = 1
	}
	byStartMin := p.passSort[side].byStartMin
	wEst := p.wEst
	wLst := p.wLst
	wEarliestEnd := p.wEarliestEnd
	wLatestEnd := p.wLatestEnd
	dur := p.dur
	dem := p.dem
	freeEnergy := p.freeEnergy
	hasMP := p.hasMP
	mpEndE := int64(0)
	if hasAnyMP {
		mpEndE = p.mpEnergyBeforeEndMax[endTask]
	}

	included := p.includedBuf[:0]
	partial := p.partialBuf[:0]
	var winFreeE int64
	maxTask := -1
	var maxTaskExtra, maxTaskLeftOv, maxTaskMinOv int64

	for beginPos := len(byStartMin) - 1; beginPos >= 0; {
		windowMin := wEst[byStartMin[beginPos].task]
		if windowMin >= windowMax {
			beginPos--
			continue
		}

		// 1. Batch all active tasks sharing windowMin so every evaluation sees
		//    the complete set of tasks starting >= windowMin.
		lastActive := -1
		for beginPos >= 0 {
			k := int(byStartMin[beginPos].task)
			if wEst[k] != windowMin {
				break
			}
			beginPos--

			kDem := dem[k]
			kFree := freeEnergy[k]
			if kDem == 0 || kFree == 0 {
				continue
			}
			lastActive = k

			if wLatestEnd[k] <= windowMax {
				included = append(included, int32(k))
				winFreeE += kFree
				continue
			}

			// Partial task: forced in-window free energy + candidate maxTask.
			var minOv int64
			if wLst[k] < windowMax {
				minOv = windowMax - wLst[k]
				mpInWin := int64(0)
				if hasMP[k] {
					mpEnd := min(wEarliestEnd[k], windowMax)
					if mpEnd > wLst[k] {
						mpInWin = mpEnd - wLst[k]
					}
				}
				if freeDurInWin := minOv - mpInWin; freeDurInWin > 0 {
					partial = append(partial, int32(k))
					winFreeE += freeDurInWin * kDem
				}
			}

			leftOv := min(dur[k], windowMax-wEst[k])
			if extraDur := leftOv - minOv; extraDur > 0 {
				if extraE := extraDur * kDem; extraE > maxTaskExtra {
					maxTask = k
					maxTaskExtra = extraE
					maxTaskLeftOv = leftOv
					maxTaskMinOv = minOv
				}
			}
		}

		if lastActive == -1 {
			continue
		}

		// 2. Check window overload and edge-finding push on maxTask.
		windowLen := windowMax - windowMin
		if windowLen <= 0 || (ubCap > 0 && windowLen > math.MaxInt64/ubCap) {
			continue
		}
		windowEnergy := ubCap * windowLen

		var mpEnergy int64
		if hasAnyMP {
			mpEnergy = mpEndE - p.mpEnergyBeforeStartMin[lastActive]
		}
		totalAll := mpEnergy + winFreeE
		if totalAll > windowEnergy {
			p.includedBuf = included
			p.partialBuf = partial
			return p.reportWindowOverload(ctx, windowMin, windowMax, ubCap, totalAll-windowEnergy-1, mirror, included, partial)
		}

		if maxTask == -1 {
			continue
		}
		avail := windowEnergy - totalAll
		if maxTaskExtra <= avail {
			continue
		}
		if !p.tryPushMaxTask(ctx, windowMin, windowMax, ubCap, avail, maxTask, maxTaskLeftOv, maxTaskMinOv, mirror, included, partial) {
			p.includedBuf = included
			p.partialBuf = partial
			return false
		}
	}

	p.includedBuf = included
	p.partialBuf = partial
	return true
}

func (p *TimeTableEdgeFinding) reportWindowOverload(
	ctx *engine.PropagationContext,
	windowMin, windowMax, ubCap, slack int64,
	mirror bool,
	included, partial []int32,
) bool {
	reason := p.buildWindowReason(windowMin, windowMax, ubCap, slack, mirror, excludeNone, 0, included, partial)
	return p.conflict(ctx, reason)
}

// tryPushMaxTask tightens start[maxTask] when maxTask cannot fit alongside the window's required energy.
func (p *TimeTableEdgeFinding) tryPushMaxTask(
	ctx *engine.PropagationContext,
	windowMin, windowMax, ubCap, avail int64,
	maxTask int,
	maxTaskLeftOv, maxTaskMinOv int64,
	mirror bool,
	included, partial []int32,
) bool {
	maxDem := p.dem[maxTask]
	otherAvail := avail + maxTaskMinOv*maxDem
	maxTotalFit := otherAvail / maxDem
	if maxTotalFit >= maxTaskLeftOv {
		return true
	}

	pred := p.wStartGE(maxTask, windowMax-maxTotalFit, mirror)
	if ctx.IsTrue(pred) {
		return true
	}
	// excess = (maxTotalFit+1)*maxDem - otherAvail = maxDem - (otherAvail % maxDem) ∈ [1, maxDem].
	slack := maxDem - 1 - (otherAvail % maxDem)
	reason := p.buildWindowReason(windowMin, windowMax, ubCap, slack, mirror, maxTask, maxTotalFit+1, included, partial)
	return p.post(ctx, pred, reason)
}

// buildWindowReason constructs an excess-minimized, lifted explanation for
// either a window overload conflict (target == excludeNone) or a start-bound
// push on target ruling out overlap >= targetReqLen with [windowMin, windowMax).
func (p *TimeTableEdgeFinding) buildWindowReason(
	windowMin, windowMax, ubCap, slack int64,
	mirror bool,
	target int,
	targetReqLen int64,
	included, partial []int32,
) []engine.Predicate {
	contribs := p.collectWindowContribs(windowMin, windowMax, mirror, target, included, partial)
	slack = p.omitRedundantContribs(contribs, slack)
	buf := p.emitWindowReason(contribs, windowMin, windowMax, ubCap, slack, mirror, target, targetReqLen)
	p.contribBuf = contribs
	p.reasonBuf = buf
	return buf
}

// collectWindowContribs gathers each task j != target at most once: included
// and partial tasks are stamped in inWindowMark before scanning mandatory-part-only tasks.
func (p *TimeTableEdgeFinding) collectWindowContribs(
	windowMin, windowMax int64,
	mirror bool,
	target int,
	included, partial []int32,
) []ttefContrib {
	p.windowGen++
	if p.windowGen == 0 {
		clear(p.inWindowMark)
		p.windowGen = 1
	}
	gen := p.windowGen
	contribs := p.contribBuf[:0]

	for _, raw := range included {
		j := int(raw)
		p.inWindowMark[j] = gen
		if j == target {
			continue
		}
		d := p.dur[j]
		lb, ub := windowMin, windowMax-d
		contribs = append(contribs, ttefContrib{
			task:         raw,
			rootEntailed: p.isContribRootEntailed(j, lb, ub, mirror),
			contrib:      d * p.dem[j],
			lb:           lb,
			ub:           ub,
			ovLen:        d,
		})
	}
	for _, raw := range partial {
		j := int(raw)
		p.inWindowMark[j] = gen
		if j == target {
			continue
		}
		lb, ub := windowMin, p.wLst[j]
		ovLen := windowMax - ub
		contribs = append(contribs, ttefContrib{
			task:         raw,
			rootEntailed: p.isContribRootEntailed(j, lb, ub, mirror),
			contrib:      ovLen * p.dem[j],
			lb:           lb,
			ub:           ub,
			ovLen:        ovLen,
		})
	}
	for j := range len(p.tasks) {
		if j == target || p.inWindowMark[j] == gen || !p.hasMP[j] {
			continue
		}
		lo := max(windowMin, p.wLst[j])
		hi := min(windowMax, p.wEarliestEnd[j])
		if lo >= hi {
			continue
		}
		ovLen := hi - lo
		lb, ub := hi-p.dur[j], lo
		contribs = append(contribs, ttefContrib{
			task:         int32(j),
			rootEntailed: p.isContribRootEntailed(j, lb, ub, mirror),
			contrib:      ovLen * p.dem[j],
			lb:           lb,
			ub:           ub,
			ovLen:        ovLen,
		})
	}
	return contribs
}

// omitRedundantContribs sorts non-root-entailed contributors first in ascending
// energy order and drops any whose energy fits within slack (= excess - 1).
func (p *TimeTableEdgeFinding) omitRedundantContribs(contribs []ttefContrib, slack int64) int64 {
	if slack <= 0 {
		return slack
	}
	ttefSortContribs(contribs)
	for i := range contribs {
		if contribs[i].rootEntailed {
			break
		}
		if contribs[i].contrib <= slack {
			slack -= contribs[i].contrib
			contribs[i].contrib = -1
		}
	}
	return slack
}

func (p *TimeTableEdgeFinding) emitWindowReason(
	contribs []ttefContrib,
	windowMin, windowMax, ubCap, slack int64,
	mirror bool,
	target int,
	targetReqLen int64,
) []engine.Predicate {
	buf := p.reasonBuf[:0]
	windowLen := windowMax - windowMin
	buf, slack = p.appendLiftedCapacity(buf, ubCap, windowLen, slack)

	if target != excludeNone {
		if windowMin > p.initWEst(target, mirror) {
			buf = append(buf, p.wStartGE(target, windowMin, mirror))
		}
		buf, slack = p.appendLiftedDemand(buf, target, p.dem[target], targetReqLen, slack)
	}

	for _, c := range contribs {
		if c.contrib < 0 {
			continue
		}
		j := int(c.task)
		if c.lb > p.initWEst(j, mirror) {
			buf = append(buf, p.wStartGE(j, c.lb, mirror))
		}
		if c.ub < p.initWLst(j, mirror) {
			buf = append(buf, p.wStartLE(j, c.ub, mirror))
		}
		buf, slack = p.appendLiftedDemand(buf, j, p.dem[j], c.ovLen, slack)
	}
	return buf
}

func (p *TimeTableEdgeFinding) isContribRootEntailed(j int, lb, ub int64, mirror bool) bool {
	return lb <= p.initWEst(j, mirror) &&
		ub >= p.initWLst(j, mirror) &&
		p.dem[j] <= p.initDemLB[j]
}

func (p *TimeTableEdgeFinding) appendLiftedCapacity(
	buf []engine.Predicate,
	ubCap, weight, slack int64,
) ([]engine.Predicate, int64) {
	if p.capacity.IsConst() {
		return buf, slack
	}
	capBound := ubCap
	if slack >= weight && p.initCapUB > ubCap {
		relax := min(slack/weight, p.initCapUB-ubCap)
		capBound += relax
		slack -= relax * weight
	}
	if capBound < p.initCapUB {
		buf = append(buf, varLE64(p.capacity, capBound))
	}
	return buf, slack
}

func (p *TimeTableEdgeFinding) appendLiftedDemand(
	buf []engine.Predicate,
	idx int,
	curDem, weight, slack int64,
) ([]engine.Predicate, int64) {
	task := p.tasks[idx]
	if task.Demand.IsConst() {
		return buf, slack
	}
	lifted := curDem
	initLB := p.initDemLB[idx]
	if slack >= weight && lifted > initLB {
		maxRelax := min(lifted-initLB, lifted-1)
		relax := min(maxRelax, slack/weight)
		lifted -= relax
		slack -= relax * weight
	}
	if lifted > initLB {
		buf = append(buf, varGE64(task.Demand, lifted))
	}
	return buf, slack
}

func (p *TimeTableEdgeFinding) post(ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) bool {
	if p.debug != nil && p.debug.checkPost != nil {
		p.debug.checkPost(p, ctx, pred, reason)
	}
	return ctx.Post(pred, reason)
}

func (p *TimeTableEdgeFinding) conflict(ctx *engine.PropagationContext, reason []engine.Predicate) bool {
	if p.debug != nil && p.debug.checkConflict != nil {
		p.debug.checkConflict(p, ctx, reason)
	}
	return ctx.Conflict(reason)
}

func (p *TimeTableEdgeFinding) wStartGE(i int, val int64, mirror bool) engine.Predicate {
	if !mirror {
		return varGE64(p.tasks[i].Start, val)
	}
	return varLE64(p.tasks[i].Start, -val-p.dur[i])
}

func (p *TimeTableEdgeFinding) wStartLE(i int, val int64, mirror bool) engine.Predicate {
	if !mirror {
		return varLE64(p.tasks[i].Start, val)
	}
	return varGE64(p.tasks[i].Start, -val-p.dur[i])
}

func (p *TimeTableEdgeFinding) initWEst(i int, mirror bool) int64 {
	if !mirror {
		return p.initStartLB[i]
	}
	return -p.initStartUB[i] - p.dur[i]
}

func (p *TimeTableEdgeFinding) initWLst(i int, mirror bool) int64 {
	if !mirror {
		return p.initStartUB[i]
	}
	return -p.initStartLB[i] - p.dur[i]
}

// ttefSortContribs places non-root-entailed contributors first in ascending
// energy order so greedy excess minimization omits small irrelevant tasks first.
// Keeping insertion sort for len <= 32 avoids indirect comparator overhead on
// small contributor slices.
func ttefSortContribs(items []ttefContrib) {
	if len(items) <= 1 {
		return
	}
	if len(items) > 32 {
		slices.SortFunc(items, ttefCmpContrib)
		return
	}
	for i := 1; i < len(items); i++ {
		key := items[i]
		j := i - 1
		for j >= 0 && ttefCmpContrib(items[j], key) > 0 {
			items[j+1] = items[j]
			j--
		}
		items[j+1] = key
	}
}

func ttefCmpContrib(a, b ttefContrib) int {
	if a.rootEntailed != b.rootEntailed {
		if !a.rootEntailed {
			return -1
		}
		return 1
	}
	if c := cmp.Compare(a.contrib, b.contrib); c != 0 {
		return c
	}
	return cmp.Compare(a.task, b.task)
}
