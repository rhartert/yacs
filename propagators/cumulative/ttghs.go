package cumulative

import (
	"errors"

	"github.com/rhartert/yacs/engine"
)

// TimeTableGHS enforces the global cumulative constraint
//
//	∀ t ∈ Z: Σ_{i : start_i <= t < start_i + dur_i} demand_i <= capacity
//
// using the Gay-Hartert-Schaus sweep-line mandatory-part profile with O(1)
// lifted interval explanations:
//
//   - A task i has a mandatory part [lst_i, earliestEnd_i) whenever dur_i > 0,
//     dem_i > 0, and lst_i = ub(start_i) < lb(start_i) + dur_i = earliestEnd_i.
//   - At any overloaded time point t, task j covering t is explained by the
//     pointwise lifted window [start_j <= t] ∧ [start_j >= t - dur_j + 1]
//     (plus lifted demand and capacity bounds when non-constant).
//   - Lower-bound filtering jumps directly past each overloaded profile
//     rectangle [r.start, r.end) in a single O(1) step, posting [start_i >= r.end]
//     explained over [lo, hi) = [min(r.end-1, est+dur_i-1), r.end) where every
//     covering task j occupies all of [lo, hi) (and symmetrically right-to-left
//     posting [start_i <= r.start-dur_i] explained over [r.start, max(r.start, lst)+1)).
//   - With variable demands, mandatory tasks also tighten [demand_i <= ubCap - effOther]
//     explained without demand_i's lower bound.
type TimeTableGHS struct {
	prof *Profile

	// Propagator-local reversible unfixed-task order for right-to-left sweeps.
	byLCT       []taskTime
	nUnfixedLCT engine.TrailedInt

	// Propagator-local filtering cursor so sibling propagators sharing prof
	// cannot mask bounds or profile changes from TimeTableGHS.
	cursor profileCursor

	debug *ttDebug // nil in production; set only by tests
}

// ttDebug holds optional test-only invariant and explanation-soundness hooks.
type ttDebug struct {
	checkProfile  func(p *TimeTableGHS, ctx *engine.PropagationContext, maxHeight, peakTime int64)
	checkPost     func(p *TimeTableGHS, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate)
	checkConflict func(p *TimeTableGHS, ctx *engine.PropagationContext, reason []engine.Predicate)
}

func (p *TimeTableGHS) post(ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) bool {
	if p.debug != nil && p.debug.checkPost != nil {
		p.debug.checkPost(p, ctx, pred, reason)
	}
	return ctx.Post(pred, reason)
}

// NewTimeTableGHS creates a cumulative timetable propagator over a copy of tasks.
func NewTimeTableGHS(tasks []Task, capacity engine.IntVar) *TimeTableGHS {
	return NewTimeTableGHSWithProfile(NewProfile(tasks, capacity))
}

// NewTimeTableGHSWithProfile creates a cumulative timetable propagator backed
// by a caller-supplied Profile that may be shared with other cumulative
// propagators on the same solver.
func NewTimeTableGHSWithProfile(prof *Profile) *TimeTableGHS {
	return &TimeTableGHS{
		prof:   prof,
		cursor: profileCursor{lastTrailLen: -1},
	}
}

// Priority returns engine.PriorityGlobal.
func (p *TimeTableGHS) Priority() int {
	return engine.PriorityGlobal
}

// Init initializes the backing Profile (idempotently), registers watches for
// this propagator, and allocates propagator-local LCT order storage.
func (p *TimeTableGHS) Init(ctx *engine.InitContext) error {
	prof := p.prof
	if prof == nil {
		return errors.New("cumulative: TimeTableGHS requires a non-nil Profile")
	}
	if err := prof.Init(ctx); err != nil {
		return err
	}
	prof.RegisterWatches(ctx)

	n := len(prof.state)
	p.byLCT = make([]taskTime, n)
	for i := range prof.state {
		st := &prof.state[i]
		p.byLCT[i] = taskTime{time: int64(st.initUB) + int64(st.dur), task: int32(i)}
	}
	p.nUnfixedLCT = engine.NewTrailedInt(ctx.Trail(), n)
	p.cursor.reset(prof.initCapUB)
	return nil
}

//go:noinline
func (p *TimeTableGHS) makeProfileDebug(ctx *engine.PropagationContext) *profileDebug {
	return &profileDebug{
		onProfile: func(maxHeight, peakTime int64) {
			if p.debug.checkProfile != nil {
				p.debug.checkProfile(p, ctx, maxHeight, peakTime)
			}
		},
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

// Propagate synchronizes the shared mandatory-part profile via Profile.prepare
// and runs bidirectional monotone-cursor filtering on task starts and demands.
func (p *TimeTableGHS) Propagate(ctx *engine.PropagationContext) bool {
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
	if len(prof.segs) == 0 {
		prof.finish(ctx, &p.cursor, ubCap, false)
		return true
	}

	maxHeight := prof.cachedMaxHeight
	ownChanged := false
	if !prof.constDemands {
		if !p.filterMandatoryDemands(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
	}

	if maxHeight+prof.cachedMaxUnfixedDem <= ubCap {
		prof.finish(ctx, &p.cursor, ubCap, ownChanged)
		return true
	}

	if prep.useDirty {
		if len(prof.dirtyLB) == 0 && len(prof.dirtyUB) == 0 {
			prof.finish(ctx, &p.cursor, ubCap, ownChanged)
			return true
		}
		if !p.filterDirtyLowerBounds(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
		if !p.filterDirtyUpperBounds(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
	} else {
		if !p.filterLowerBounds(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
		if !p.filterUpperBounds(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
	}

	prof.finish(ctx, &p.cursor, ubCap, ownChanged)
	return true
}

func (p *TimeTableGHS) prepareByLCT(ctx *engine.PropagationContext) []taskTime {
	return p.prof.compactUnfixedOrder(ctx, p.byLCT, &p.nUnfixedLCT, true)
}

// filterLowerBounds sweeps unfixed tasks in ascending est order against the
// sentinel-framed profile using a single monotone cursor, jumping lb(start_i)
// past each overloaded segment in O(1) with lifted explanations.
func (p *TimeTableGHS) filterLowerBounds(ctx *engine.PropagationContext, maxHeight, ubCap int64, ownMPChanged *bool) bool {
	prof := p.prof
	active := prof.prepareByEST(ctx)
	if len(active) == 0 {
		return true
	}

	state := prof.state
	segs := prof.segs
	endIdx := len(segs) - 2
	profileStart := segs[1].start
	profileEnd := segs[endIdx].start
	cursor := 1
	shared := prof.hasSharedStarts

	for _, entry := range active {
		i := int(entry.task)
		st := &state[i]
		dem := int64(st.dem)
		if dem <= 0 || maxHeight+dem <= ubCap {
			continue
		}

		est := entry.time
		dur := int64(st.dur)
		if shared {
			est = int64(ctx.LowerBound(st.start))
			if est == int64(ctx.UpperBound(st.start)) {
				continue
			}
			if est < segs[cursor].start {
				cursor = 1
			}
		}
		if est >= profileEnd {
			if !shared {
				break
			}
			continue
		}
		if est+dur <= profileStart {
			continue
		}

		for segs[cursor+1].start <= est {
			cursor++
		}

		if !p.filterTaskLBFrom(ctx, i, est, cursor, endIdx, ubCap, ownMPChanged) {
			return false
		}
	}
	return true
}

func (p *TimeTableGHS) filterDirtyLowerBounds(ctx *engine.PropagationContext, maxHeight, ubCap int64, ownMPChanged *bool) bool {
	prof := p.prof
	if len(prof.dirtyLB) == 0 {
		return true
	}
	if len(prof.dirtyLB) > 8 {
		return p.filterLowerBounds(ctx, maxHeight, ubCap, ownMPChanged)
	}
	state := prof.state
	segs := prof.segs
	endIdx := len(segs) - 2
	profileStart := segs[1].start
	profileEnd := segs[endIdx].start
	shared := prof.hasSharedStarts
	for _, i := range prof.dirtyLB {
		st := &state[i]
		dem := int64(st.dem)
		if dem <= 0 || maxHeight+dem <= ubCap {
			continue
		}
		est := int64(st.est)
		if shared {
			est = int64(ctx.LowerBound(st.start))
			if est == int64(ctx.UpperBound(st.start)) {
				continue
			}
		}
		dur := int64(st.dur)
		if est >= profileEnd || est+dur <= profileStart {
			continue
		}
		k := firstSegEndingAfter(segs, est)
		if !p.filterTaskLBFrom(ctx, i, est, k, endIdx, ubCap, ownMPChanged) {
			return false
		}
	}
	return true
}

func (p *TimeTableGHS) filterTaskLBFrom(
	ctx *engine.PropagationContext,
	i int,
	est int64,
	startSeg, endIdx int,
	ubCap int64,
	ownMPChanged *bool,
) bool {
	prof := p.prof
	segs := prof.segs
	st := &prof.state[i]
	startVar := st.start
	dur := int64(st.dur)
	dem := int64(st.dem)
	initEst := est
	oldLst := int64(st.profLst)
	oldEarliestEnd := int64(st.profEst) + dur
	hasMP := st.flags&flagProfHasMP != 0

	for j := startSeg; j < endIdx; j++ {
		rStart := segs[j].start
		if rStart >= est+dur {
			break
		}
		rHeight := segs[j].height
		if rHeight == 0 {
			continue
		}
		rEnd := segs[j+1].start
		if rEnd <= est {
			continue
		}
		if hasMP && est == initEst && rStart >= oldLst {
			break
		}

		// Exact because prof.segs splits at every mandatory-part boundary, so
		// task i's mandatory part either covers [rStart, rEnd) completely or is disjoint.
		effHeight := rHeight
		if hasMP && oldLst <= rStart && rEnd <= oldEarliestEnd {
			effHeight -= dem
		}
		if effHeight+dem <= ubCap {
			continue
		}

		// Every covering task j occupies all of [lo, hi) ⊆ [rStart, rEnd),
		// ruling out start_i ∈ [lo-dur+1, rEnd-1] in a single step independent
		// of segment width (reduces to pointwise at rEnd-1 when est+dur >= rEnd).
		lo := min(rEnd-1, est+dur-1)
		hi := rEnd
		reason := p.buildTaskFilterReason(i, j, rStart, lo, hi, ubCap, true)
		if !p.post(ctx, varGE64(startVar, rEnd), reason) {
			return false
		}
		est = int64(ctx.LowerBound(startVar))
		if (hasMP && est+dur > oldEarliestEnd) || (!hasMP && est+dur > int64(st.lst)) {
			*ownMPChanged = true
		}
	}
	if est != initEst {
		st.est = int32(est)
		prof.noteTaskBoundChanged(&p.cursor)
	}
	return true
}

// filterUpperBounds is the right-to-left symmetric dual of filterLowerBounds,
// sweeping unfixed tasks in descending lct order against the same profile with
// a single backward monotone cursor.
func (p *TimeTableGHS) filterUpperBounds(ctx *engine.PropagationContext, maxHeight, ubCap int64, ownMPChanged *bool) bool {
	active := p.prepareByLCT(ctx)
	if len(active) == 0 {
		return true
	}

	prof := p.prof
	state := prof.state
	segs := prof.segs
	endIdx := len(segs) - 2
	profileStart := segs[1].start
	profileEnd := segs[endIdx].start
	cursor := endIdx - 1
	shared := prof.hasSharedStarts

	for _, entry := range active {
		i := int(entry.task)
		st := &state[i]
		dem := int64(st.dem)
		if dem <= 0 || maxHeight+dem <= ubCap {
			continue
		}

		dur := int64(st.dur)
		lct := entry.time
		lst := lct - dur
		if shared {
			lst = int64(ctx.UpperBound(st.start))
			lct = lst + dur
			if int64(ctx.LowerBound(st.start)) == lst {
				continue
			}
			if lct > segs[cursor+1].start {
				cursor = endIdx - 1
			}
		}
		if lct <= profileStart {
			if !shared {
				break
			}
			continue
		}
		if lst >= profileEnd {
			continue
		}

		for segs[cursor].start >= lct {
			cursor--
		}

		if !p.filterTaskUBFrom(ctx, i, lst, cursor, ubCap, ownMPChanged) {
			return false
		}
	}
	return true
}

func (p *TimeTableGHS) filterDirtyUpperBounds(ctx *engine.PropagationContext, maxHeight, ubCap int64, ownMPChanged *bool) bool {
	prof := p.prof
	if len(prof.dirtyUB) == 0 {
		return true
	}
	if len(prof.dirtyUB) > 8 {
		return p.filterUpperBounds(ctx, maxHeight, ubCap, ownMPChanged)
	}
	state := prof.state
	segs := prof.segs
	profileStart := segs[1].start
	profileEnd := segs[len(segs)-2].start
	shared := prof.hasSharedStarts
	for _, i := range prof.dirtyUB {
		st := &state[i]
		dem := int64(st.dem)
		if dem <= 0 || maxHeight+dem <= ubCap {
			continue
		}
		lst := int64(st.lst)
		if shared {
			lst = int64(ctx.UpperBound(st.start))
			if int64(ctx.LowerBound(st.start)) == lst {
				continue
			}
		}
		dur := int64(st.dur)
		if lst+dur <= profileStart || lst >= profileEnd {
			continue
		}
		k := lastSegStartingBefore(segs, lst+dur)
		if k < 1 {
			continue
		}
		if !p.filterTaskUBFrom(ctx, i, lst, k, ubCap, ownMPChanged) {
			return false
		}
	}
	return true
}

func (p *TimeTableGHS) filterTaskUBFrom(
	ctx *engine.PropagationContext,
	i int,
	lst int64,
	startSeg int,
	ubCap int64,
	ownMPChanged *bool,
) bool {
	prof := p.prof
	segs := prof.segs
	st := &prof.state[i]
	startVar := st.start
	dur := int64(st.dur)
	dem := int64(st.dem)
	initLst := lst
	oldLst := int64(st.profLst)
	oldEarliestEnd := int64(st.profEst) + dur
	hasMP := st.flags&flagProfHasMP != 0

	for j := startSeg; j >= 1; j-- {
		rEnd := segs[j+1].start
		if rEnd <= lst {
			break
		}
		rHeight := segs[j].height
		if rHeight == 0 {
			continue
		}
		rStart := segs[j].start
		if rStart >= lst+dur {
			continue
		}
		if hasMP && lst == oldLst && rEnd <= oldEarliestEnd {
			break
		}

		// Exact because prof.segs splits at every mandatory-part boundary, so
		// task i's mandatory part either covers [rStart, rEnd) completely or is disjoint.
		effHeight := rHeight
		if hasMP && oldLst <= rStart && rEnd <= oldEarliestEnd {
			effHeight -= dem
		}
		if effHeight+dem <= ubCap {
			continue
		}

		// Every covering task j occupies all of [lo, hi) ⊆ [rStart, rEnd),
		// ruling out start_i ∈ [rStart-dur+1, hi-1] in a single step.
		lo := rStart
		hi := max(rStart, lst) + 1
		reason := p.buildTaskFilterReason(i, j, rStart, lo, hi, ubCap, false)
		if !p.post(ctx, varLE64(startVar, rStart-dur), reason) {
			return false
		}
		lst = int64(ctx.UpperBound(startVar))
		if (hasMP && lst < oldLst) || (!hasMP && lst < int64(st.est)+dur) {
			*ownMPChanged = true
		}
	}
	if lst != initLst {
		st.lst = int32(lst)
		prof.noteTaskBoundChanged(&p.cursor)
	}
	return true
}

// filterMandatoryDemands tightens demand upper bounds for tasks that already
// have a mandatory part whenever the remaining profile height plus ub(demand_i)
// exceeds ubCap.
func (p *TimeTableGHS) filterMandatoryDemands(
	ctx *engine.PropagationContext,
	maxHeight, ubCap int64,
	ownChanged *bool,
) bool {
	prof := p.prof
	state := prof.state
	segs := prof.segs
	endIdx := len(segs) - 2
	for _, i := range prof.mpTasks {
		st := &state[i]
		if st.flags&flagConstDem != 0 {
			continue
		}
		task := prof.tasks[i]
		lbDem := int64(st.profDem)
		ubDem := int64(ctx.UpperBound(task.Demand))
		if ubDem <= lbDem || maxHeight-lbDem+ubDem <= ubCap {
			continue
		}
		mpStart := int64(st.profLst)
		mpEnd := int64(st.profEst) + int64(st.dur)
		k := firstSegEndingAfter(segs, mpStart)
		for j := k; j < endIdx; j++ {
			rStart := segs[j].start
			if rStart >= mpEnd {
				break
			}
			rHeight := segs[j].height
			if rHeight == 0 {
				continue
			}
			// Exact because prof.segs splits at every mandatory-part boundary.
			effOther := rHeight - lbDem
			if effOther+ubDem <= ubCap {
				continue
			}
			newMax := ubCap - effOther
			t := max(mpStart, rStart)
			reason := p.buildMandatoryDemandReason(i, j, rStart, t, effOther, ubCap)
			if !p.post(ctx, varLE64(task.Demand, newMax), reason) {
				return false
			}
			*ownChanged = true
			ubDem = int64(ctx.UpperBound(task.Demand))
			if ubDem <= lbDem || maxHeight-lbDem+ubDem <= ubCap {
				break
			}
		}
	}
	return true
}

// buildMandatoryDemandReason explains [demand_i <= ubCap - effOther] at time t
// using lifted capacity, task i's lifted window covering t (omitting demand_i's
// lower bound so the explanation stays valid across demand relaxations), and a
// minimal covering subset of other tasks at t summing to at least effOther.
func (p *TimeTableGHS) buildMandatoryDemandReason(taskIdx, segIdx int, segStart, t, effOther, ubCap int64) []engine.Predicate {
	prof := p.prof
	var cover []int
	var sumOther int64
	if effOther > 0 {
		cover, sumOther = prof.collectCoveringSubsetCached(taskIdx, excludeNone, segIdx, segStart, effOther-1)
	}
	slack := sumOther - effOther

	buf := prof.reasonBuf[:0]
	buf, slack = prof.appendLiftedCapacity(buf, ubCap, slack)
	if effOther > 0 {
		st := &prof.state[taskIdx]
		if t < int64(st.initUB) {
			buf = append(buf, varLE64(st.start, t))
		}
		liftedStart := t - int64(st.dur) + 1
		if liftedStart > int64(st.initLB) {
			buf = append(buf, varGE64(st.start, liftedStart))
		}
		buf = prof.appendCoveringTasks(buf, cover, t, t+1, slack)
	}
	prof.reasonBuf = buf
	return buf
}

// buildTaskFilterReason explains pushing task i past overloaded sub-interval
// [lo, hi) (either [start_i >= hi] when filterLB is true, or
// [start_i <= lo - dur_i] otherwise) using task i's lifted bound plus a minimal
// subset of other tasks covering all of [lo, hi) whose demands with task i exceed ubCap.
func (p *TimeTableGHS) buildTaskFilterReason(taskIdx, segIdx int, segStart, lo, hi, ubCap int64, filterLB bool) []engine.Predicate {
	prof := p.prof
	st := &prof.state[taskIdx]
	demI := int64(st.dem)
	cover, sumOther := prof.collectCoveringSubsetCached(taskIdx, excludeNone, segIdx, segStart, ubCap-demI)
	slack := sumOther + demI - ubCap - 1

	buf := prof.reasonBuf[:0]
	if filterLB {
		liftedStart := lo - int64(st.dur) + 1
		if liftedStart > int64(st.initLB) {
			buf = append(buf, varGE64(st.start, liftedStart))
		}
	} else if hi-1 < int64(st.initUB) {
		buf = append(buf, varLE64(st.start, hi-1))
	}

	buf, slack = prof.appendLiftedCapacity(buf, ubCap, slack)
	buf, slack = prof.appendLiftedDemand(buf, taskIdx, slack)
	buf = prof.appendCoveringTasks(buf, cover, lo, hi, slack)
	prof.reasonBuf = buf
	return buf
}
