package cumulative

import (
	"errors"
	"math"

	"github.com/rhartert/yacs/engine"
)

// TimeTableDisjunctive enforces the global cumulative constraint
//
//	∀ t ∈ Z: Σ_{i : start_i <= t < start_i + dur_i} demand_i <= capacity
//
// using Time-Table Disjunctive Reasoning (TTDR) from Gay, Hartert, and Schaus
// (CPAIOR 2015) over an unmirrored, potentially shared per-resource Profile:
//
//   - Free-part decomposition splits each active task i into its mandatory part
//     [lst_i, earliestEnd_i) (if any) and its free part i_f with mandatory
//     overlapping interval moi(i_f) = [a, b]:
//   - With mandatory part (lst_i < earliestEnd_i): freeDur = lst_i - est_i,
//     freeEct = lst_i, backFreeEst = earliestEnd_i, and moi(i_f) = [lst_i - 1, earliestEnd_i].
//     Every valid placement of an unfixed task i executes at a or b (extOnly = true).
//   - Without mandatory part (lst_i >= earliestEnd_i): freeDur = dur_i,
//     freeEct = earliestEnd_i, backFreeEst = lst_i, and moi(i_f) = [earliestEnd_i - 1, lst_i].
//     Every valid placement of i intersects [a, b].
//   - Propositions 6 & 7 compute the guaranteed profile consumption minCons:
//     when hasMP || (b - a) <= freeDur, every placement hits an extremity so
//     minCons = min(height(a), height(b)); otherwise minCons is the minimum
//     height across the closed interval [a, b].
//   - Both the forward lower-bound pass and the backward upper-bound pass query
//     the same unmirrored Profile (time mirroring maps t' to -t' - 1). When the
//     forward pass posts nothing, the backward pass reuses the profile, moi
//     intervals, and pushing candidate list directly.
//   - Explanations select root-entailed mandatory parts first and highest
//     demands next via Profile's cover cache, lift capacity and task demands
//     without double-spending slack, and merge covering task bounds across
//     points and segments.
type TimeTableDisjunctive struct {
	prof *Profile

	// Propagator-local filtering cursor so sibling propagators sharing prof
	// cannot mask bounds or profile changes from TTDR.
	cursor profileCursor

	// Unmirrored per-pass working state packed into 64-byte cache lines
	// (updated locally without mutating prof.state). unfixed lists active
	// unfixed task indices in ascending task order.
	work    []ttdrTaskWork
	unfixed []int32

	// Reusable Algorithm 3 candidate buffers.
	pushing []ttdrCandidate
	pushed  []int32

	// Reusable explanation-building buffers (zero steady-state allocations).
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

// ttdrTaskWork packs hot per-task working coordinates into a single 64-byte
// cache line so candidate selection and the pair sweep avoid multi-slice
// gathers and strided prof.state reads.
type ttdrTaskWork struct {
	freeDur     int64
	freeEct     int64
	backFreeEst int64
	moiA        int64
	moiB        int64
	curEst      int32
	curLst      int32
	dur         int32
	dem         int32
	hasMP       bool
	_           [7]byte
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
// over a copy of tasks backed by its own Profile.
func NewTimeTableDisjunctive(tasks []Task, capacity engine.IntVar) *TimeTableDisjunctive {
	return NewTimeTableDisjunctiveWithProfile(NewProfile(tasks, capacity))
}

// NewTimeTableDisjunctiveWithProfile creates a TTDR propagator backed by a
// caller-supplied Profile that may be shared with other cumulative propagators
// (such as TimeTableGHS) on the same solver.
func NewTimeTableDisjunctiveWithProfile(prof *Profile) *TimeTableDisjunctive {
	return &TimeTableDisjunctive{
		prof:   prof,
		cursor: profileCursor{lastTrailLen: -1},
	}
}

// Priority returns engine.PriorityGlobal + 1 so TTDR drains after TimeTableGHS.
func (p *TimeTableDisjunctive) Priority() int {
	return engine.PriorityGlobal + 1
}

// Init initializes the backing Profile (idempotently), registers watches for
// this propagator, and allocates reusable TTDR scratch buffers.
func (p *TimeTableDisjunctive) Init(ctx *engine.InitContext) error {
	prof := p.prof
	if prof == nil {
		return errors.New("cumulative: TimeTableDisjunctive requires a non-nil Profile")
	}
	if err := prof.Init(ctx); err != nil {
		return err
	}
	prof.RegisterWatches(ctx)

	p.allocScratch(len(prof.state))
	p.cursor.reset(prof.initCapUB)
	return nil
}

func (p *TimeTableDisjunctive) allocScratch(n int) {
	p.work = make([]ttdrTaskWork, n)
	p.unfixed = make([]int32, 0, n)

	p.pushing = make([]ttdrCandidate, 0, n)
	p.pushed = make([]int32, 0, n)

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

//go:noinline
func (p *TimeTableDisjunctive) makeProfileDebug(ctx *engine.PropagationContext) *profileDebug {
	return &profileDebug{
		onPost: func(pred engine.Predicate, reason []engine.Predicate) {
			if p.debug.checkPost != nil {
				p.debug.checkPost(p, ctx, pred, reason)
			}
		},
		onConflict: func(reason []engine.Predicate) {
			if p.debug.checkConflict != nil {
				p.debug.checkConflict(p, ctx, reason)
			}
		},
	}
}

// Propagate synchronizes the backing Profile via Profile.prepare and runs
// forward (lower-bound) and backward (upper-bound) TTDR passes over the same
// unmirrored profile. Unlike TimeTableGHS, TTDR never returns early on an
// empty profile because static high-demand pairs still push with minCons = 0.
func (p *TimeTableDisjunctive) Propagate(ctx *engine.PropagationContext) bool {
	prof := p.prof
	var dbg *profileDebug
	if p.debug != nil {
		dbg = p.makeProfileDebug(ctx)
	}

	prep, ok := prof.prepare(ctx, &p.cursor, dbg)
	if !ok || prep.skip {
		return ok
	}
	ubCap := prep.ubCap
	if len(prof.tasks) == 0 {
		prof.finish(ctx, &p.cursor, ubCap, false)
		return true
	}

	anyPosted := prep.peakPosted
	maxFreeDur, maxDem1, maxDem2 := p.preparePassCoords(ctx)
	var bounds ttdrPushBounds
	hasPushing := false
	if len(p.unfixed) >= 2 && canAnyPairPush(ubCap, maxDem1, maxDem2, prof.cachedMaxHeight) {
		bounds, hasPushing = p.selectPushingCandidates(ubCap, maxFreeDur, maxDem1, maxDem2, prof.cachedMaxHeight)
	}
	fwdPushed := false
	if hasPushing {
		if maxPushedDem, hasPushed := p.selectPushed(bounds, false); hasPushed {
			ok, fwdPushed = p.sweepPairs(ctx, ubCap, maxPushedDem, false)
			if !ok {
				return false
			}
			anyPosted = anyPosted || fwdPushed
		}
	}

	// Reuse the unmirrored profile, moi intervals, and pushing candidates
	// verbatim when the forward pass posted nothing; otherwise refresh first.
	if anyPosted {
		prep, ok = prof.prepare(ctx, &p.cursor, dbg)
		if !ok {
			return false
		}
		ubCap = prep.ubCap
		anyPosted = anyPosted || prep.peakPosted
		maxFreeDur, maxDem1, maxDem2 = p.preparePassCoords(ctx)
		hasPushing = false
		if len(p.unfixed) >= 2 && canAnyPairPush(ubCap, maxDem1, maxDem2, prof.cachedMaxHeight) {
			bounds, hasPushing = p.selectPushingCandidates(ubCap, maxFreeDur, maxDem1, maxDem2, prof.cachedMaxHeight)
		}
	}

	if hasPushing {
		if maxPushedDem, hasPushed := p.selectPushed(bounds, true); hasPushed {
			ok, bwdPushed := p.sweepPairs(ctx, ubCap, maxPushedDem, true)
			if !ok {
				return false
			}
			anyPosted = anyPosted || bwdPushed
		}
	}

	prof.finish(ctx, &p.cursor, ubCap, anyPosted)
	return true
}

func canAnyPairPush(ubCap, maxDem1, maxDem2, maxHeight int64) bool {
	return maxDem1 > ubCap || maxDem2 > ubCap-maxDem1 || ubCap-maxDem1-maxDem2 < maxHeight
}

func (p *TimeTableDisjunctive) preparePassCoords(ctx *engine.PropagationContext) (maxFreeDur, maxDem1, maxDem2 int64) {
	prof := p.prof
	state := prof.state
	shared := prof.hasSharedStarts
	work := p.work
	unfixed := p.unfixed[:0]

	for i := range state {
		st := &state[i]
		dem32 := st.dem
		if dem32 <= 0 {
			continue
		}
		est32 := st.est
		lst32 := st.lst
		if shared {
			est32 = ctx.LowerBound(st.start)
			lst32 = ctx.UpperBound(st.start)
		}
		// Fixed tasks have freeDur == 0 (since dur >= 1 implies lst < est+dur)
		// and are excluded from unfixed, so all downstream consumers skip them.
		if lst32 <= est32 {
			continue
		}
		dur32 := st.dur
		est := int64(est32)
		lst := int64(lst32)
		dur := int64(dur32)
		earliestEnd := est + dur

		w := &work[i]
		w.curEst = est32
		w.curLst = lst32
		w.dur = dur32
		w.dem = dem32

		var freeDur int64
		if lst < earliestEnd {
			w.hasMP = true
			freeDur = lst - est
			w.freeDur = freeDur
			w.freeEct = lst
			w.backFreeEst = earliestEnd
			w.moiA = lst - 1
			w.moiB = earliestEnd
		} else {
			w.hasMP = false
			freeDur = dur
			w.freeDur = dur
			w.freeEct = earliestEnd
			w.backFreeEst = lst
			w.moiA = earliestEnd - 1
			w.moiB = lst
		}

		unfixed = append(unfixed, int32(i))
		if freeDur > maxFreeDur {
			maxFreeDur = freeDur
		}
		if dem := int64(dem32); dem > maxDem2 {
			if dem >= maxDem1 {
				maxDem2 = maxDem1
				maxDem1 = dem
			} else {
				maxDem2 = dem
			}
		}
	}
	p.unfixed = unfixed
	return maxFreeDur, maxDem1, maxDem2
}

type ttdrPushBounds struct {
	maxMoiA int64
	minMoiB int64
	minGap  int64
}

// selectPushingCandidates filters tasks whose mandatory overlapping interval
// can collide with another unfixed task under Propositions 6 & 7, computing
// both forward and backward candidate envelope bounds in one pass.
func (p *TimeTableDisjunctive) selectPushingCandidates(
	ubCap, maxFreeDur, maxDem1, maxDem2, maxHeight int64,
) (ttdrPushBounds, bool) {
	work := p.work
	unfixed := p.unfixed
	pushing := p.pushing[:0]
	bounds := ttdrPushBounds{
		maxMoiA: math.MinInt64,
		minMoiB: math.MaxInt64,
		minGap:  math.MaxInt64,
	}

	for _, i32 := range unfixed {
		w := &work[i32]
		moiA := w.moiA
		moiB := w.moiB
		if moiB-moiA+1 > maxFreeDur {
			continue
		}
		cand, keep, gap := p.evalPushingCandidate(i32, w, ubCap, maxDem1, maxDem2, maxHeight)
		if !keep {
			continue
		}
		pushing = append(pushing, cand)
		if moiA > bounds.maxMoiA {
			bounds.maxMoiA = moiA
		}
		if moiB < bounds.minMoiB {
			bounds.minMoiB = moiB
		}
		if gap < bounds.minGap {
			bounds.minGap = gap
		}
	}
	p.pushing = pushing
	return bounds, len(pushing) > 0
}

// evalPushingCandidate checks demand and profile-consumption bounds for a task
// that already passed the interval-width filter. Kept out of line so the loop
// in selectPushingCandidates stays register-light for rejected tasks.
//
//go:noinline
func (p *TimeTableDisjunctive) evalPushingCandidate(
	i32 int32,
	w *ttdrTaskWork,
	ubCap, maxDem1, maxDem2, maxHeight int64,
) (ttdrCandidate, bool, int64) {
	prof := p.prof
	dem := int64(w.dem)
	capRem1 := ubCap - maxDem1
	// Since canAnyPairPush guaranteed maxDem1 + maxDem2 + maxHeight > ubCap,
	// minPush1 is strictly below maxDem1, so dem <= minPush1 never skips the
	// maxDem1 task itself without needing a separate dem == maxDem1 branch.
	if capRem1 >= 0 && maxHeight <= capRem1 && dem <= capRem1-maxHeight {
		return ttdrCandidate{}, false, 0
	}
	capRem := capRem1
	if dem == maxDem1 {
		capRem = ubCap - maxDem2
	}
	moiA := w.moiA
	moiB := w.moiB
	extOnly := w.hasMP || (moiB-moiA) <= w.freeDur
	hasCutoff := capRem >= dem
	var minCons int64
	switch {
	case len(prof.segs) < 3:
		if hasCutoff {
			return ttdrCandidate{}, false, 0
		}
	case hasCutoff:
		cutoff := capRem - dem
		if extOnly {
			hA := prof.heightAt(moiA)
			if hA <= cutoff {
				return ttdrCandidate{}, false, 0
			}
			hB := prof.heightAt(moiB)
			if hB <= cutoff {
				return ttdrCandidate{}, false, 0
			}
			minCons = min(hA, hB)
		} else {
			var keep bool
			minCons, keep = prof.minHeightClosedAbove(moiA, moiB, cutoff)
			if !keep {
				return ttdrCandidate{}, false, 0
			}
		}
	default:
		// When dem + otherMax > ubCap (cutoff < 0), compute exact minCons
		// so sweepPairs keeps the true gap for smaller tasks dem_j < otherMax.
		if extOnly {
			minCons = min(prof.heightAt(moiA), prof.heightAt(moiB))
		} else {
			minCons = prof.minHeightClosed(moiA, moiB)
		}
	}
	return ttdrCandidate{task: i32, extOnly: extOnly, minCons: minCons}, true, ubCap - dem - minCons
}

func (p *TimeTableDisjunctive) selectPushed(bounds ttdrPushBounds, backward bool) (maxPushedDem int64, ok bool) {
	work := p.work
	unfixed := p.unfixed
	pushed := p.pushed[:0]
	minGap := bounds.minGap
	for _, j32 := range unfixed {
		w := &work[j32]
		demJ := int64(w.dem)
		if demJ <= minGap {
			continue
		}
		var hit bool
		if !backward {
			hit = int64(w.curEst) <= bounds.maxMoiA && bounds.minMoiB < w.freeEct
		} else {
			lctJ := int64(w.curLst) + int64(w.dur)
			hit = lctJ > bounds.minMoiB && w.backFreeEst <= bounds.maxMoiA
		}
		if hit {
			pushed = append(pushed, j32)
			if demJ > maxPushedDem {
				maxPushedDem = demJ
			}
		}
	}
	p.pushed = pushed
	return maxPushedDem, len(pushed) > 0
}

func (p *TimeTableDisjunctive) sweepPairs(
	ctx *engine.PropagationContext,
	ubCap, maxPushedDem int64,
	backward bool,
) (ok, changed bool) {
	prof := p.prof
	state := prof.state
	shared := prof.hasSharedStarts
	work := p.work
	pushing := p.pushing
	pushed := p.pushed

	for _, cand := range pushing {
		i := int(cand.task)
		wi := &work[i]
		gap := ubCap - int64(wi.dem) - cand.minCons
		if gap >= maxPushedDem {
			continue
		}
		a := wi.moiA
		b := wi.moiB

		for _, j32 := range pushed {
			j := int(j32)
			wj := &work[j]
			if j == i || int64(wj.dem) <= gap {
				continue
			}
			var pred engine.Predicate
			if !backward {
				estJ := int64(wj.curEst)
				if shared {
					estJ = int64(ctx.LowerBound(state[j].start))
				}
				if estJ > a || wj.freeEct <= b {
					continue
				}
				pred = varGE64(state[j].start, a+1)
			} else {
				lstJ := int64(wj.curLst)
				if shared {
					lstJ = int64(ctx.UpperBound(state[j].start))
				}
				durJ := int64(wj.dur)
				if lstJ+durJ <= b || wj.backFreeEst > a {
					continue
				}
				pred = varLE64(state[j].start, b-durJ)
			}
			reason := p.buildPushReason(i, j, a, b, cand.extOnly, ubCap, backward)
			if !p.post(ctx, pred, reason) {
				return false, changed
			}
			if !backward {
				wj.curEst = ctx.LowerBound(state[j].start)
			} else {
				wj.curLst = ctx.UpperBound(state[j].start)
			}
			changed = true
		}
	}
	return true, changed
}

// buildPushReason builds a lifted explanation for [start_j >= moiA + 1]
// (forward) or [start_j <= moiB - dur_j] (backward) using Profile's cached
// covering subsets. Slack lifting is strictly partitioned: global excess
// (minAcc + dem_i + dem_j - ubCap - 1) is spent first on capacity, dem_i, and
// dem_j; each required point/segment then lifts its own covering task demands
// strictly from its remaining local slack, and shared covering tasks merge to
// their tightest required start window and demand.
func (p *TimeTableDisjunctive) buildPushReason(
	i, j int,
	moiA, moiB int64,
	extOnly bool,
	ubCap int64,
	backward bool,
) []engine.Predicate {
	state := p.prof.state
	demI := int64(state[i].dem)
	demJ := int64(state[j].dem)
	minAcc := p.collectRequiredCovers(i, j, moiA, moiB, extOnly, ubCap-demI-demJ)
	capBound, liftedI, liftedJ := p.liftPairAndCapacity(i, j, ubCap, minAcc)
	if len(p.segOff) > 0 {
		p.mergeCoveringRequirements(capBound - liftedI - liftedJ)
	}
	return p.emitPushReason(i, j, moiA, moiB, capBound, liftedI, liftedJ, backward)
}

func (p *TimeTableDisjunctive) collectRequiredCovers(
	i, j int,
	moiA, moiB int64,
	extOnly bool,
	threshold int64,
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
		if acc := p.recordPointCover(i, j, moiA, threshold); acc < minAcc {
			minAcc = acc
		}
		if acc := p.recordPointCover(i, j, moiB, threshold); acc < minAcc {
			minAcc = acc
		}
		return minAcc
	}

	segs := p.prof.segs
	if len(segs) < 3 {
		return 0
	}
	endIdx := len(segs) - 2
	for k := firstSegEndingAfter(segs, moiA); k < endIdx && segs[k].start <= moiB; k++ {
		lo := max(segs[k].start, moiA)
		hi := min(segs[k+1].start, moiB+1)
		acc := p.recordSegCover(i, j, k, segs[k].start, segs[k].height, lo, hi, threshold)
		if acc < minAcc {
			minAcc = acc
		}
	}
	return minAcc
}

func (p *TimeTableDisjunctive) recordPointCover(exA, exB int, pt, threshold int64) int64 {
	segs := p.prof.segs
	if len(segs) < 3 || pt < segs[1].start || pt >= segs[len(segs)-2].start {
		return p.recordEmptySeg(pt, pt+1)
	}
	segIdx := firstSegEndingAfter(segs, pt)
	if segs[segIdx].height == 0 {
		return p.recordEmptySeg(pt, pt+1)
	}
	return p.recordSegCover(exA, exB, segIdx, segs[segIdx].start, segs[segIdx].height, pt, pt+1, threshold)
}

func (p *TimeTableDisjunctive) recordEmptySeg(lo, hi int64) int64 {
	p.segOff = append(p.segOff, len(p.coverPool))
	p.segLen = append(p.segLen, 0)
	p.segLo = append(p.segLo, lo)
	p.segHi = append(p.segHi, hi)
	p.segAcc = append(p.segAcc, 0)
	return 0
}

func (p *TimeTableDisjunctive) recordSegCover(
	exA, exB, segIdx int,
	segStart, segHeight, lo, hi, threshold int64,
) int64 {
	if segHeight == 0 {
		return p.recordEmptySeg(lo, hi)
	}
	cover, acc := p.prof.collectCoveringSubsetCached(exA, exB, segIdx, segStart, threshold)
	p.segOff = append(p.segOff, len(p.coverPool))
	p.segLen = append(p.segLen, len(cover))
	p.segLo = append(p.segLo, lo)
	p.segHi = append(p.segHi, hi)
	p.segAcc = append(p.segAcc, acc)
	for _, k := range cover {
		p.coverPool = append(p.coverPool, int32(k))
	}
	return acc
}

func (p *TimeTableDisjunctive) liftPairAndCapacity(
	i, j int,
	ubCap, minAcc int64,
) (capBound, demI, demJ int64) {
	prof := p.prof
	state := prof.state
	globalSlack := minAcc + int64(state[i].dem) + int64(state[j].dem) - ubCap - 1
	capBound = ubCap
	if !prof.constCap && globalSlack > 0 && prof.initCapUB > capBound {
		relax := min(globalSlack, prof.initCapUB-capBound)
		capBound += relax
		globalSlack -= relax
	}
	demI, relaxedI := prof.liftDemandVal(i, globalSlack)
	globalSlack -= relaxedI
	demJ, _ = prof.liftDemandVal(j, globalSlack)
	return capBound, demI, demJ
}

func (p *TimeTableDisjunctive) mergeCoveringRequirements(effThreshold int64) {
	p.reqGen++
	if p.reqGen == 0 {
		clear(p.reqStamp)
		p.reqGen = 1
	}
	prof := p.prof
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
			liftedDem, relax := prof.liftDemandVal(k, localSlack)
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
	backward bool,
) []engine.Predicate {
	prof := p.prof
	state := prof.state
	tasks := prof.tasks
	stI := &state[i]
	stJ := &state[j]

	buf := p.reasonBuf[:0]
	if !backward {
		if lb := moiB - int64(stJ.dur) + 1; lb > int64(stJ.initLB) {
			buf = append(buf, varGE64(stJ.start, lb))
		}
		if lb := moiA - int64(stI.dur) + 1; lb > int64(stI.initLB) {
			buf = append(buf, varGE64(stI.start, lb))
		}
		if moiB < int64(stI.initUB) {
			buf = append(buf, varLE64(stI.start, moiB))
		}
	} else {
		if moiA < int64(stJ.initUB) {
			buf = append(buf, varLE64(stJ.start, moiA))
		}
		if moiB < int64(stI.initUB) {
			buf = append(buf, varLE64(stI.start, moiB))
		}
		if lb := moiA - int64(stI.dur) + 1; lb > int64(stI.initLB) {
			buf = append(buf, varGE64(stI.start, lb))
		}
	}

	if !prof.constCap && capBound < prof.initCapUB {
		buf = append(buf, varLE64(prof.capacity, capBound))
	}
	if stI.flags&flagConstDem == 0 && demI > int64(stI.initDemLB) {
		buf = append(buf, varGE64(tasks[i].Demand, demI))
	}
	if stJ.flags&flagConstDem == 0 && demJ > int64(stJ.initDemLB) {
		buf = append(buf, varGE64(tasks[j].Demand, demJ))
	}

	if len(p.segOff) > 0 {
		for _, k := range p.reqTasks {
			stK := &state[k]
			if p.reqLo[k] < int64(stK.initUB) {
				buf = append(buf, varLE64(stK.start, p.reqLo[k]))
			}
			if lb := p.reqHi[k] - int64(stK.dur); lb > int64(stK.initLB) {
				buf = append(buf, varGE64(stK.start, lb))
			}
			if stK.flags&flagConstDem == 0 && p.reqDem[k] > int64(stK.initDemLB) {
				buf = append(buf, varGE64(tasks[k].Demand, p.reqDem[k]))
			}
		}
	}
	p.reasonBuf = buf
	return buf
}

func (p *TimeTableDisjunctive) post(ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) bool {
	if p.debug != nil && p.debug.checkPost != nil {
		p.debug.checkPost(p, ctx, pred, reason)
	}
	return ctx.Post(pred, reason)
}
