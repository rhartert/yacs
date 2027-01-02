package cumulative

import (
	"cmp"
	"errors"
	"math"
	"slices"

	"github.com/rhartert/yacs/engine"
)

const (
	deltaTaskThreshold = 4
	undoDeltaThreshold = 4
	maxDeltaEvents     = 24
	profileBloatSlack  = 24
)

const (
	flagProfHasMP uint8 = 1 << iota
	flagProfRoot
	flagConstDem
)

// taskState packs hot mutable and static per-task fields into a single
// 64-byte cache line to avoid multi-slice gathers across dirty checks,
// sorting, filtering, and explanation construction.
type taskState struct {
	start     engine.IntVar // 12 bytes
	dur       int32         // 4 bytes
	est       int32         // 4 bytes
	lst       int32         // 4 bytes
	profLst   int32         // 4 bytes
	profEst   int32         // 4 bytes
	profDem   int32         // 4 bytes
	dem       int32         // 4 bytes
	mpStamp   uint32        // 4 bytes
	initLB    int32         // 4 bytes
	initUB    int32         // 4 bytes
	initDemLB int32         // 4 bytes
	flags     uint8         // 1 byte
	_         [7]byte       // pad to 64 bytes
}

type deltaEvent struct {
	time  int64
	delta int64
}

type undoDelta struct {
	taskIdx     int32
	oldProfLst  int32
	oldProfEst  int32
	oldProfDem  int32
	oldFlags    uint8
	addedMPTask bool
	_           [2]byte
	start       int64
	end         int64
	delta       int64
}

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
	tasks     []Task
	state     []taskState
	capacity  engine.IntVar
	initCapUB int64

	// Static-model flags computed once in Init.
	constCap          bool
	constDemands      bool
	hasSharedStarts   bool
	rootDemandChecked bool
	maxConstDem       int64

	// Persistent value-packed sorted mandatory-part endpoint lists.
	scp      []taskTime // sorted by ascending lst
	ecp      []taskTime // sorted by ascending earliestEnd
	scpDirty bool
	stampGen uint32

	// Generation-stamped per-segment covering-task cache (reset on profile change).
	coverCacheStamp []uint32
	coverCacheOff   []int32
	coverCacheLen   []int32
	coverCacheData  []int32
	coverCacheGen   uint32

	// Reversible unfixed-task partitions for monotone bidirectional sweeps.
	// Entries in [nUnfixed..n) are frozen at the current decision level and
	// never permuted so TrailedInt rollback restores the exact active set.
	byEST        []taskTime
	byLCT        []taskTime
	nUnfixedEST  engine.TrailedInt
	nUnfixedLCT  engine.TrailedInt
	fixedScratch []taskTime

	// Epoch-tracked incremental profile reuse (Tier 1).
	// nextEpoch is strictly monotonic (never trailed) so a match between the
	// trailed slot and last* guarantees no backtrack occurred since that snapshot.
	nextEpoch           uint64
	profileEpoch        engine.TrailedUint64
	lastProfileEpoch    uint64
	filterEpoch         engine.TrailedUint64
	lastFilterEpoch     uint64
	lastTrailLen        int
	cachedUbCap         int64
	cachedMaxHeight     int64
	cachedPeakTime      int64
	cachedMaxUnfixedDem int64

	// Tier-2 incremental forward delta-merge and shallow-backtrack undo log.
	undoLog        []undoDelta
	undoWatermark  engine.TrailedInt
	deltaTasks     []int
	deltaEvents    []deltaEvent
	profileScratch []profileSeg

	// Reusable per-Propagate scratch buffers (zero steady-state allocations).
	dirtyLB   []int
	dirtyUB   []int
	mpTasks   []int
	profile   []profileSeg // sentinel-framed: [(-∞,0), ..., (end,0), (+∞,0)]
	coverBuf  []int
	reasonBuf []engine.Predicate

	debug *ttDebug // nil in production; set only by tests
}

// taskTime pairs a sort key with its task index for cache-local sorting.
type taskTime struct {
	time int64
	task int32
}

// profileSeg represents half-open interval [seg.start, next.start) at height.
// Adjacent equal-height positive segments from distinct tasks are kept split
// so every task covering lo ∈ [start, end) covers the entire segment.
type profileSeg struct {
	start  int64
	height int64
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

func (p *TimeTableGHS) conflict(ctx *engine.PropagationContext, reason []engine.Predicate) bool {
	if p.debug != nil && p.debug.checkConflict != nil {
		p.debug.checkConflict(p, ctx, reason)
	}
	return ctx.Conflict(reason)
}

// NewTimeTableGHS creates a cumulative timetable propagator over a copy of tasks.
func NewTimeTableGHS(tasks []Task, capacity engine.IntVar) *TimeTableGHS {
	cp := make([]Task, len(tasks))
	copy(cp, tasks)
	return &TimeTableGHS{
		tasks:    cp,
		capacity: capacity,
	}
}

// Priority returns engine.PriorityGlobal.
func (p *TimeTableGHS) Priority() int {
	return engine.PriorityGlobal
}

// Init validates task durations, filters out inert zero-duration or
// non-positive-demand tasks, registers watches, and allocates scratch buffers.
func (p *TimeTableGHS) Init(ctx *engine.InitContext) error {
	active := p.tasks[:0]
	for _, t := range p.tasks {
		if t.Duration < 0 {
			return errors.New("cumulative: TimeTableGHS task duration must be non-negative")
		}
		if t.Duration == 0 || ctx.InitUpperBound(t.Demand) <= 0 {
			continue
		}
		active = append(active, t)
	}
	p.tasks = active

	ctx.WatchUpperBound(p.capacity)
	p.constCap = p.capacity.IsConst()
	p.initCapUB = int64(ctx.InitUpperBound(p.capacity))

	n := len(p.tasks)
	p.state = make([]taskState, n)
	p.constDemands = true
	p.hasSharedStarts = false
	p.rootDemandChecked = false
	p.maxConstDem = 0

	var seenStarts map[engine.DomainID]struct{}
	if n > 1 {
		seenStarts = make(map[engine.DomainID]struct{}, n)
	}
	for i, t := range p.tasks {
		ctx.WatchBounds(t.Start)
		// WatchLowerBound suffices for variable demand UB filtering because a
		// pure upper-bound decrease cannot violate effOther + ubDem <= ubCap if
		// it did not already violate it when effOther or ubCap last tightened.
		ctx.WatchLowerBound(t.Demand)
		if !t.Start.IsConst() && seenStarts != nil {
			if _, dup := seenStarts[t.Start.ID]; dup {
				p.hasSharedStarts = true
			} else {
				seenStarts[t.Start.ID] = struct{}{}
			}
		}
		var flags uint8
		if t.Demand.IsConst() {
			flags |= flagConstDem
		} else {
			p.constDemands = false
		}
		initLB := ctx.InitLowerBound(t.Start)
		initUB := ctx.InitUpperBound(t.Start)
		initDem := ctx.InitLowerBound(t.Demand)
		p.state[i] = taskState{
			start:     t.Start,
			dur:       t.Duration,
			dem:       initDem,
			initLB:    initLB,
			initUB:    initUB,
			initDemLB: initDem,
			flags:     flags,
		}
		if int64(initDem) > p.maxConstDem {
			p.maxConstDem = int64(initDem)
		}
	}

	p.scp = make([]taskTime, 0, n)
	p.ecp = make([]taskTime, 0, n)
	p.scpDirty = false
	p.stampGen = 0
	maxProfCap := 2*n + 3 + profileBloatSlack
	p.coverCacheStamp = make([]uint32, maxProfCap)
	p.coverCacheOff = make([]int32, maxProfCap)
	p.coverCacheLen = make([]int32, maxProfCap)
	p.coverCacheData = make([]int32, 0, max(64, 8*n))
	p.coverCacheGen = 0
	p.byEST = make([]taskTime, n)
	p.byLCT = make([]taskTime, n)
	for i := range p.state {
		st := &p.state[i]
		p.byEST[i] = taskTime{time: int64(st.initLB), task: int32(i)}
		p.byLCT[i] = taskTime{time: int64(st.initUB) + int64(st.dur), task: int32(i)}
	}
	p.nUnfixedEST = engine.NewTrailedInt(ctx.Trail(), n)
	p.nUnfixedLCT = engine.NewTrailedInt(ctx.Trail(), n)
	p.fixedScratch = make([]taskTime, 0, n)
	p.nextEpoch = 0
	p.profileEpoch = engine.NewTrailedUint64(ctx.Trail(), 0)
	p.lastProfileEpoch = 1 // deliberately != 0 so first Propagate builds profile
	p.filterEpoch = engine.NewTrailedUint64(ctx.Trail(), 0)
	p.lastFilterEpoch = 1
	p.lastTrailLen = -1
	p.undoLog = make([]undoDelta, 0, 32)
	p.undoWatermark = engine.NewTrailedInt(ctx.Trail(), 0)
	p.deltaTasks = make([]int, 0, deltaTaskThreshold+1)
	p.deltaEvents = make([]deltaEvent, 0, maxDeltaEvents)
	p.profileScratch = make([]profileSeg, 0, 2*n+3)
	p.dirtyLB = make([]int, 0, n)
	p.dirtyUB = make([]int, 0, n)
	p.mpTasks = make([]int, 0, n)
	p.profile = make([]profileSeg, 0, 2*n+3)
	p.coverBuf = make([]int, 0, n)
	p.reasonBuf = make([]engine.Predicate, 0, 3*n+3)
	return nil
}

// Propagate checks single-task demand bounds, maintains the mandatory-part
// profile incrementally (skipping rebuilds when no MP changed and returning in
// O(1) on clean self-wakeups), checks/tightens peak capacity, and runs
// bidirectional monotone-cursor filtering on task starts.
func (p *TimeTableGHS) Propagate(ctx *engine.PropagationContext) bool {
	if !p.hasSharedStarts &&
		p.lastTrailLen >= 0 &&
		ctx.TrailLen() == p.lastTrailLen &&
		p.profileEpoch.Value() == p.lastProfileEpoch &&
		p.filterEpoch.Value() == p.lastFilterEpoch &&
		p.undoWatermark.Value() == len(p.undoLog) {
		if p.debug != nil && p.debug.checkProfile != nil {
			p.debug.checkProfile(p, ctx, p.cachedMaxHeight, p.cachedPeakTime)
		}
		return true
	}

	if ctx.LowerBound(p.capacity) < 0 {
		if !p.post(ctx, varGE64(p.capacity, 0), nil) {
			return false
		}
	}

	ubCap := int64(ctx.UpperBound(p.capacity))
	if p.constCap && p.constDemands && !p.rootDemandChecked {
		if !p.checkSingleTaskDemands(ctx, ubCap) {
			return false
		}
		p.rootDemandChecked = true
	}

	profileValid := p.profileEpoch.Value() == p.lastProfileEpoch
	if profileValid {
		if pendingUndo := len(p.undoLog) - p.undoWatermark.Value(); pendingUndo > 0 {
			if pendingUndo <= undoDeltaThreshold && p.undoProfileDeltas(pendingUndo) {
				// p.profile, p.mpTasks, and prof* rolled back in O(m).
				// Invalidate lastFilterEpoch without trailing so checkDirtyTasks
				// refreshes est/lst/dem for all active tasks.
				p.nextEpoch++
				p.lastFilterEpoch = p.nextEpoch
			} else {
				profileValid = false
			}
		}
	}

	if profileValid {
		deltaState, _ := p.checkDirtyTasks(ctx, ubCap)
		switch deltaState {
		case dirtyNoMPChange:
			return p.propagateWithCachedProfile(ctx, ubCap)
		case dirtySmallMPDelta:
			if ubCap == p.cachedUbCap &&
				len(p.profile) > 0 &&
				len(p.profile) <= 2*len(p.mpTasks)+profileBloatSlack {
				return p.applyForwardDeltasAndPropagate(ctx, ubCap)
			}
		}
	}

	p.undoLog = p.undoLog[:0]
	p.undoWatermark.Set(0)
	maxHeight, peakTime, maxUnfixedDem := p.buildProfile(ctx, ubCap)
	p.recordProfileSnapshot(ubCap, maxHeight, peakTime, maxUnfixedDem)

	if !p.rootDemandChecked {
		if !p.checkSingleTaskDemands(ctx, ubCap) {
			return false
		}
	}

	if p.debug != nil && p.debug.checkProfile != nil {
		p.debug.checkProfile(p, ctx, maxHeight, peakTime)
	}

	if maxHeight > ubCap {
		reason := p.buildOverloadReason(peakTime, ubCap)
		return p.conflict(ctx, reason)
	}

	if len(p.profile) == 0 {
		if !p.hasSharedStarts {
			p.lastTrailLen = ctx.TrailLen()
		}
		return true
	}

	if maxHeight > int64(ctx.LowerBound(p.capacity)) {
		reason := p.buildPeakReason(peakTime)
		if !p.post(ctx, varGE64(p.capacity, maxHeight), reason) {
			return false
		}
	}

	ownChanged := false
	if !p.constDemands {
		if !p.filterMandatoryDemands(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
	}

	if maxHeight+maxUnfixedDem <= ubCap {
		if !p.hasSharedStarts && !ownChanged {
			p.lastTrailLen = ctx.TrailLen()
		} else {
			p.lastTrailLen = -1
		}
		return true
	}

	if !p.filterLowerBounds(ctx, maxHeight, ubCap, &ownChanged) {
		return false
	}
	if !p.filterUpperBounds(ctx, maxHeight, ubCap, &ownChanged) {
		return false
	}
	if !p.hasSharedStarts && !ownChanged {
		p.lastTrailLen = ctx.TrailLen()
	} else {
		p.lastTrailLen = -1
	}
	return true
}

func (p *TimeTableGHS) bumpProfileEpoch() {
	p.nextEpoch++
	p.lastProfileEpoch = p.nextEpoch
	p.profileEpoch.Set(p.nextEpoch)
	p.lastFilterEpoch = p.nextEpoch
	p.filterEpoch.Set(p.nextEpoch)
}

func (p *TimeTableGHS) bumpFilterEpoch() {
	p.nextEpoch++
	p.lastFilterEpoch = p.nextEpoch
	p.filterEpoch.Set(p.nextEpoch)
}

func (p *TimeTableGHS) nextStampGen() uint32 {
	p.stampGen++
	if p.stampGen == 0 {
		for i := range p.state {
			p.state[i].mpStamp = 0
		}
		p.stampGen = 1
	}
	return p.stampGen
}

func (p *TimeTableGHS) recordProfileSnapshot(
	ubCap, maxHeight, peakTime, maxUnfixedDem int64,
) {
	p.cachedUbCap = ubCap
	p.cachedMaxHeight = maxHeight
	p.cachedPeakTime = peakTime
	p.cachedMaxUnfixedDem = maxUnfixedDem
	p.lastTrailLen = -1
	p.bumpProfileEpoch()
}

type dirtyResult uint8

const (
	dirtyNoMPChange dirtyResult = iota
	dirtySmallMPDelta
	dirtyFullRebuild
)

// checkDirtyTasks scans active tasks when p.profile is still valid for the
// current branch. It collects up to deltaTaskThreshold tasks with new/extended
// MPs in p.deltaTasks; when no MP changed, p.dirtyLB and p.dirtyUB hold the
// tasks whose bounds tightened (or all unfixed tasks if filterEpoch rolled back).
// It also returns whether filterEpoch matched lastFilterEpoch before any bump.
func (p *TimeTableGHS) checkDirtyTasks(ctx *engine.PropagationContext, ubCap int64) (dirtyResult, bool) {
	dirtyLB := p.dirtyLB[:0]
	dirtyUB := p.dirtyUB[:0]
	deltaTasks := p.deltaTasks[:0]
	overflowDelta := false
	filterValid := p.filterEpoch.Value() == p.lastFilterEpoch
	bumpedFilter := !filterValid
	if !filterValid {
		p.bumpFilterEpoch()
	}
	ensureFilterBump := func() {
		if !bumpedFilter {
			p.bumpFilterEpoch()
			bumpedFilter = true
		}
	}

	if p.constDemands {
		state := p.state
		byEST := p.byEST
		nActive := p.nUnfixedEST.Value()
		for r := range nActive {
			i := int(byEST[r].task)
			st := &state[i]
			curEst := ctx.LowerBound(st.start)
			curLst := ctx.UpperBound(st.start)
			curEct := int64(curEst) + int64(st.dur)
			if st.profDem > 0 && int64(curLst) < curEct {
				if st.flags&flagProfHasMP == 0 || curLst < st.profLst || curEst > st.profEst {
					if len(deltaTasks) >= deltaTaskThreshold {
						p.dirtyLB = dirtyLB
						p.dirtyUB = dirtyUB
						p.deltaTasks = deltaTasks
						return dirtyFullRebuild, true
					}
					deltaTasks = append(deltaTasks, i)
					ensureFilterBump()
					st.est = curEst
					st.lst = curLst
					continue
				}
			}
			if curEst == curLst {
				continue
			}
			if !filterValid {
				ensureFilterBump()
				st.est = curEst
				st.lst = curLst
				dirtyLB = append(dirtyLB, i)
				dirtyUB = append(dirtyUB, i)
				continue
			}
			if curEst != st.est {
				ensureFilterBump()
				st.est = curEst
				dirtyLB = append(dirtyLB, i)
			}
			if curLst != st.lst {
				ensureFilterBump()
				st.lst = curLst
				dirtyUB = append(dirtyUB, i)
			}
		}
		p.dirtyLB = dirtyLB
		p.dirtyUB = dirtyUB
		p.deltaTasks = deltaTasks
		if len(deltaTasks) == 0 {
			return dirtyNoMPChange, true
		}
		return dirtySmallMPDelta, true
	}

	for i, task := range p.tasks {
		st := &p.state[i]
		curEst := ctx.LowerBound(st.start)
		curLst := ctx.UpperBound(st.start)
		curEct := int64(curEst) + int64(st.dur)
		curDem := ctx.LowerBound(task.Demand)
		if curDem > 0 && int64(curLst) < curEct {
			if st.flags&flagProfHasMP == 0 || curLst < st.profLst || curEst > st.profEst || curDem > st.profDem {
				if len(deltaTasks) >= deltaTaskThreshold || (!p.rootDemandChecked && int64(curDem) > ubCap) {
					overflowDelta = true
					break
				}
				deltaTasks = append(deltaTasks, i)
				ensureFilterBump()
				st.est = curEst
				st.lst = curLst
				st.dem = curDem
				if int64(curDem) > p.cachedMaxUnfixedDem && curEst != curLst {
					p.cachedMaxUnfixedDem = int64(curDem)
				}
				continue
			}
		}
		demChanged := !filterValid || curDem != st.dem
		if demChanged {
			ensureFilterBump()
			st.dem = curDem
			if int64(curDem) > p.cachedMaxUnfixedDem && curEst != curLst {
				p.cachedMaxUnfixedDem = int64(curDem)
			}
			if !p.rootDemandChecked && int64(curDem) > ubCap {
				overflowDelta = true
				break
			}
		}
		if curEst == curLst {
			continue
		}
		if !filterValid || curEst != st.est || demChanged {
			ensureFilterBump()
			st.est = curEst
			dirtyLB = append(dirtyLB, i)
		}
		if !filterValid || curLst != st.lst || demChanged {
			ensureFilterBump()
			st.lst = curLst
			dirtyUB = append(dirtyUB, i)
		}
	}
	p.dirtyLB = dirtyLB
	p.dirtyUB = dirtyUB
	p.deltaTasks = deltaTasks
	if overflowDelta {
		return dirtyFullRebuild, true
	}
	if len(deltaTasks) == 0 {
		return dirtyNoMPChange, true
	}
	return dirtySmallMPDelta, true
}

// applyForwardDeltasAndPropagate merges the small batch of MP additions in
// p.deltaTasks directly into p.profile in O(m) time, recording reversible
// entries in p.undoLog so shallow backtracks also avoid full rebuilds.
func (p *TimeTableGHS) applyForwardDeltasAndPropagate(ctx *engine.PropagationContext, ubCap int64) bool {
	evs := p.deltaEvents[:0]

	for _, i := range p.deltaTasks {
		st := &p.state[i]
		curLst := int64(st.lst)
		curEct := int64(st.est) + int64(st.dur)
		curDem := int64(st.dem)
		oldDem := int64(st.profDem)
		if p.constDemands {
			curDem = oldDem
		}
		oldFlags := st.flags
		oldHasMP := oldFlags&flagProfHasMP != 0
		oldLst := int64(st.profLst)
		oldEct := int64(st.profEst) + int64(st.dur)
		firstForTask := true

		pushDelta := func(start, end, delta int64) {
			evs = append(evs,
				deltaEvent{time: start, delta: delta},
				deltaEvent{time: end, delta: -delta},
			)
			addedMP := firstForTask && !oldHasMP
			if addedMP {
				p.mpTasks = append(p.mpTasks, i)
			}
			p.undoLog = append(p.undoLog, undoDelta{
				taskIdx:     int32(i),
				oldProfLst:  st.profLst,
				oldProfEst:  st.profEst,
				oldProfDem:  st.profDem,
				oldFlags:    oldFlags,
				addedMPTask: addedMP,
				start:       start,
				end:         end,
				delta:       delta,
			})
			firstForTask = false
		}

		if !oldHasMP {
			pushDelta(curLst, curEct, curDem)
		} else {
			if curLst < oldLst {
				pushDelta(curLst, oldLst, curDem)
			}
			if curDem > oldDem {
				pushDelta(oldLst, oldEct, curDem-oldDem)
			}
			if curEct > oldEct {
				pushDelta(oldEct, curEct, curDem)
			}
		}

		st.profLst = st.lst
		st.profEst = st.est
		st.profDem = int32(curDem)
		newFlags := (st.flags | flagProfHasMP) &^ flagProfRoot
		if st.profLst == st.initUB && st.profEst == st.initLB && st.profDem == st.initDemLB {
			newFlags |= flagProfRoot
		}
		st.flags = newFlags
	}
	p.deltaEvents = evs

	if !p.rootDemandChecked {
		if !p.checkSingleTaskDemands(ctx, ubCap) {
			// Invalidate profileEpoch match since prof*/mpTasks were mutated.
			p.nextEpoch++
			p.lastProfileEpoch = p.nextEpoch
			return false
		}
	}

	sortDeltaEventsAsc(evs)
	p.scpDirty = true
	p.resetCoverCache()
	maxHeight, peakTime, overloaded := p.mergeDeltaEvents(evs, ubCap, p.rootDemandChecked)
	if overloaded {
		if p.debug != nil && p.debug.checkProfile != nil {
			p.debug.checkProfile(p, ctx, maxHeight, peakTime)
		}
		reason := p.buildOverloadReason(peakTime, ubCap)
		// Invalidate cached profile so post-backtrack wakeup rebuilds cleanly.
		p.nextEpoch++
		p.lastProfileEpoch = p.nextEpoch
		return p.conflict(ctx, reason)
	}

	p.undoWatermark.Set(len(p.undoLog))
	p.cachedMaxHeight = maxHeight
	p.cachedPeakTime = peakTime
	p.lastTrailLen = -1

	if p.debug != nil && p.debug.checkProfile != nil {
		p.debug.checkProfile(p, ctx, maxHeight, peakTime)
	}

	if maxHeight > ubCap {
		reason := p.buildOverloadReason(peakTime, ubCap)
		return p.conflict(ctx, reason)
	}

	if len(p.profile) == 0 {
		if !p.hasSharedStarts {
			p.lastTrailLen = ctx.TrailLen()
		}
		return true
	}

	if !p.constCap && maxHeight > int64(ctx.LowerBound(p.capacity)) {
		reason := p.buildPeakReason(peakTime)
		if !p.post(ctx, varGE64(p.capacity, maxHeight), reason) {
			return false
		}
	}

	ownChanged := false
	if !p.constDemands {
		if !p.filterMandatoryDemands(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
	}

	if maxHeight+p.cachedMaxUnfixedDem <= ubCap {
		if !p.hasSharedStarts && !ownChanged {
			p.lastTrailLen = ctx.TrailLen()
		} else {
			p.lastTrailLen = -1
		}
		return true
	}

	if !p.filterLowerBounds(ctx, maxHeight, ubCap, &ownChanged) {
		return false
	}
	if !p.filterUpperBounds(ctx, maxHeight, ubCap, &ownChanged) {
		return false
	}
	if !p.hasSharedStarts && !ownChanged {
		p.lastTrailLen = ctx.TrailLen()
	} else {
		p.lastTrailLen = -1
	}
	return true
}

// undoProfileDeltas pops the top count entries from p.undoLog (LIFO), restores
// per-task prof* snapshots and p.mpTasks, and merges their negated deltas into
// p.profile in O(m). Returns false if the profile should fall back to rebuild.
func (p *TimeTableGHS) undoProfileDeltas(count int) bool {
	evs := p.deltaEvents[:0]
	target := len(p.undoLog) - count
	for idx := len(p.undoLog) - 1; idx >= target; idx-- {
		u := p.undoLog[idx]
		st := &p.state[u.taskIdx]
		st.profLst = u.oldProfLst
		st.profEst = u.oldProfEst
		st.profDem = u.oldProfDem
		st.flags = (st.flags &^ (flagProfHasMP | flagProfRoot)) | (u.oldFlags & (flagProfHasMP | flagProfRoot))
		if u.addedMPTask {
			p.mpTasks = p.mpTasks[:len(p.mpTasks)-1]
		}
		evs = append(evs,
			deltaEvent{time: u.start, delta: -u.delta},
			deltaEvent{time: u.end, delta: u.delta},
		)
	}
	p.undoLog = p.undoLog[:target]
	p.deltaEvents = evs

	sortDeltaEventsAsc(evs)
	maxHeight, peakTime, _ := p.mergeDeltaEvents(evs, p.cachedUbCap, false)
	p.cachedMaxHeight = maxHeight
	p.cachedPeakTime = peakTime
	p.lastTrailLen = -1
	p.scpDirty = true
	p.resetCoverCache()
	return len(p.profile) <= 2*len(p.mpTasks)+profileBloatSlack
}

func (p *TimeTableGHS) mergeDeltaEvents(
	deltas []deltaEvent,
	ubCap int64,
	earlyAbort bool,
) (maxHeight, peakTime int64, overloaded bool) {
	prof := p.profile
	if len(prof) < 2 {
		return 0, 0, false
	}
	dst := p.profileScratch[:0]
	dst = append(dst, profileSeg{start: math.MinInt64, height: 0})

	pi, pEnd := 1, len(prof)-1
	di, dEnd := 0, len(deltas)
	var baseHeight, deltaHeight int64
	prevZero := true

	for pi < pEnd || di < dEnd {
		t := int64(math.MaxInt64)
		if pi < pEnd {
			t = prof[pi].start
		}
		if di < dEnd && deltas[di].time < t {
			t = deltas[di].time
		}

		if pi < pEnd && prof[pi].start == t {
			baseHeight = prof[pi].height
			pi++
		}
		for di < dEnd && deltas[di].time == t {
			deltaHeight += deltas[di].delta
			di++
		}

		curHeight := baseHeight + deltaHeight
		if curHeight > maxHeight {
			maxHeight = curHeight
			peakTime = t
			if earlyAbort && curHeight > ubCap {
				return maxHeight, peakTime, true
			}
		}
		if curHeight > 0 {
			dst = append(dst, profileSeg{start: t, height: curHeight})
			prevZero = false
		} else if !prevZero {
			dst = append(dst, profileSeg{start: t, height: 0})
			prevZero = true
		}
	}

	if prevZero && len(dst) == 1 {
		// All mandatory parts removed; restore empty-profile convention.
		p.profile = dst[:0]
		p.profileScratch = prof
		return 0, 0, false
	}
	dst = append(dst, profileSeg{start: math.MaxInt64, height: 0})
	p.profile = dst
	p.profileScratch = prof
	return maxHeight, peakTime, false
}

func sortDeltaEventsAsc(evs []deltaEvent) {
	for i := 1; i < len(evs); i++ {
		key := evs[i]
		j := i - 1
		for j >= 0 && evs[j].time > key.time {
			evs[j+1] = evs[j]
			j--
		}
		evs[j+1] = key
	}
}

// propagateWithCachedProfile reuses the unchanged p.profile, only re-filtering
// dirty tasks (or all unfixed tasks if ubCap tightened).
func (p *TimeTableGHS) propagateWithCachedProfile(ctx *engine.PropagationContext, ubCap int64) bool {
	maxHeight := p.cachedMaxHeight
	peakTime := p.cachedPeakTime

	if !p.rootDemandChecked {
		if !p.checkSingleTaskDemands(ctx, ubCap) {
			return false
		}
	}

	if p.debug != nil && p.debug.checkProfile != nil {
		p.debug.checkProfile(p, ctx, maxHeight, peakTime)
	}

	if maxHeight > ubCap {
		reason := p.buildOverloadReason(peakTime, ubCap)
		return p.conflict(ctx, reason)
	}

	if len(p.profile) == 0 {
		if !p.hasSharedStarts {
			p.lastTrailLen = ctx.TrailLen()
		}
		return true
	}

	if !p.constCap && maxHeight > int64(ctx.LowerBound(p.capacity)) {
		reason := p.buildPeakReason(peakTime)
		if !p.post(ctx, varGE64(p.capacity, maxHeight), reason) {
			return false
		}
	}

	capTightened := ubCap < p.cachedUbCap
	if capTightened {
		p.undoLog = p.undoLog[:0]
		p.undoWatermark.Set(0)
		p.cachedUbCap = ubCap
		p.bumpProfileEpoch()
	}

	ownChanged := false
	if !p.constDemands {
		if !p.filterMandatoryDemands(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
	}

	if maxHeight+p.cachedMaxUnfixedDem <= ubCap {
		if !p.hasSharedStarts && !ownChanged {
			p.lastTrailLen = ctx.TrailLen()
		} else {
			p.lastTrailLen = -1
		}
		return true
	}

	if capTightened {
		if !p.filterLowerBounds(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
		if !p.filterUpperBounds(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
	} else {
		if len(p.dirtyLB) == 0 && len(p.dirtyUB) == 0 {
			if !p.hasSharedStarts && !ownChanged {
				p.lastTrailLen = ctx.TrailLen()
			} else {
				p.lastTrailLen = -1
			}
			return true
		}
		if !p.filterDirtyLowerBounds(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
		if !p.filterDirtyUpperBounds(ctx, maxHeight, ubCap, &ownChanged) {
			return false
		}
	}

	if !p.hasSharedStarts && !ownChanged {
		p.lastTrailLen = ctx.TrailLen()
	} else {
		p.lastTrailLen = -1
	}
	return true
}

// checkSingleTaskDemands catches individual task demand overloads (dem_i > ubCap)
// and tightens lb(capacity) >= dem_i even when no task has a mandatory part yet,
// since every active task (dur >= 1) executes at t = start_i.
func (p *TimeTableGHS) checkSingleTaskDemands(ctx *engine.PropagationContext, ubCap int64) bool {
	lbCap := int64(ctx.LowerBound(p.capacity))
	for i := range p.state {
		st := &p.state[i]
		dem := int64(st.dem)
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
			if st.flags&flagConstDem == 0 && st.dem > st.initDemLB {
				buf = append(buf, varGE64(p.tasks[i].Demand, dem))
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

// buildProfile computes mandatory parts [lst_i, earliestEnd_i), incrementally
// updates persistent scp/ecp arrays, and merges them in O(k) linear time into
// a sentinel-framed profile. When p.rootDemandChecked is true, it aborts early
// as soon as curHeight > ubCap.
func (p *TimeTableGHS) buildProfile(ctx *engine.PropagationContext, ubCap int64) (maxHeight, peakTime, maxUnfixedDem int64) {
	p.mpTasks = p.mpTasks[:0]
	p.profile = p.profile[:0]

	gen := p.nextStampGen()
	constDem := p.constDemands
	for i := range p.state {
		st := &p.state[i]
		est := ctx.LowerBound(st.start)
		lst := ctx.UpperBound(st.start)
		earliestEnd := int64(est) + int64(st.dur)
		dem := st.dem
		if !constDem {
			dem = ctx.LowerBound(p.tasks[i].Demand)
			st.dem = dem
		}

		st.est = est
		st.lst = lst
		st.profLst = lst
		st.profEst = est
		st.profDem = dem

		if est != lst && int64(dem) > maxUnfixedDem {
			maxUnfixedDem = int64(dem)
		}
		flags := st.flags &^ (flagProfHasMP | flagProfRoot)
		if dem > 0 && int64(lst) < earliestEnd {
			flags |= flagProfHasMP
			if lst == st.initUB && est == st.initLB && dem == st.initDemLB {
				flags |= flagProfRoot
			}
			p.mpTasks = append(p.mpTasks, i)
			st.mpStamp = gen
		}
		st.flags = flags
	}

	if len(p.mpTasks) == 0 {
		return 0, 0, maxUnfixedDem
	}

	p.syncSortedEndpoints(gen)
	p.scpDirty = false
	p.resetCoverCache()
	maxHeight, peakTime = p.mergeEndpointsIntoProfile(ubCap, p.rootDemandChecked)
	return maxHeight, peakTime, maxUnfixedDem
}

func (p *TimeTableGHS) resetCoverCache() {
	p.coverCacheGen++
	if p.coverCacheGen == 0 {
		clear(p.coverCacheStamp)
		p.coverCacheGen = 1
	}
	p.coverCacheData = p.coverCacheData[:0]
}

// ensureSCPSynced lazily refreshes and sorts p.scp from p.mpTasks / profLst
// when incremental delta-merge or undo marked it dirty.
func (p *TimeTableGHS) ensureSCPSynced() {
	if !p.scpDirty {
		return
	}
	gen := p.nextStampGen()
	state := p.state
	for _, idx := range p.mpTasks {
		state[idx].mpStamp = gen
	}
	scp := p.scp
	keep := 0
	for _, entry := range scp {
		idx := entry.task
		st := &state[idx]
		if st.mpStamp == gen {
			scp[keep] = taskTime{time: int64(st.profLst), task: idx}
			keep++
		}
	}
	scp = scp[:keep]
	if len(scp) < len(p.mpTasks) {
		seenGen := p.nextStampGen()
		for _, entry := range scp {
			state[entry.task].mpStamp = seenGen
		}
		for _, idx := range p.mpTasks {
			st := &state[idx]
			if st.mpStamp != seenGen {
				scp = append(scp, taskTime{time: int64(st.profLst), task: int32(idx)})
			}
		}
	}
	incrementalSortAsc(scp)
	p.scp = scp
	p.scpDirty = false
}

// syncSortedEndpoints compacts persistent scp/ecp to the tasks stamped with gen
// (preserving prior relative order), appends new MP tasks, and re-sorts
// adaptively in O(k) on nearly-sorted updates.
func (p *TimeTableGHS) syncSortedEndpoints(gen uint32) {
	state := p.state
	scp := p.scp
	keep := 0
	for _, entry := range scp {
		idx := entry.task
		st := &state[idx]
		if st.mpStamp == gen {
			scp[keep] = taskTime{time: int64(st.lst), task: idx}
			keep++
		}
	}
	scp = scp[:keep]

	ecp := p.ecp
	keepE := 0
	for _, entry := range ecp {
		idx := entry.task
		st := &state[idx]
		if st.mpStamp == gen {
			ecp[keepE] = taskTime{time: int64(st.est) + int64(st.dur), task: idx}
			keepE++
		}
	}
	ecp = ecp[:keepE]

	if len(ecp) < len(p.mpTasks) {
		seenGen := p.nextStampGen()
		for _, entry := range ecp {
			state[entry.task].mpStamp = seenGen
		}
		for _, idx := range p.mpTasks {
			st := &state[idx]
			if st.mpStamp != seenGen {
				ecp = append(ecp, taskTime{time: int64(st.est) + int64(st.dur), task: int32(idx)})
			}
		}
	}
	if len(scp) < len(p.mpTasks) {
		seenGen := p.nextStampGen()
		for _, entry := range scp {
			state[entry.task].mpStamp = seenGen
		}
		for _, idx := range p.mpTasks {
			st := &state[idx]
			if st.mpStamp != seenGen {
				scp = append(scp, taskTime{time: int64(st.lst), task: int32(idx)})
			}
		}
	}

	incrementalSortAsc(scp)
	incrementalSortAsc(ecp)
	p.scp = scp
	p.ecp = ecp
}

// mergeEndpointsIntoProfile performs an O(k) two-list merge of sorted scp and
// ecp into the sentinel-framed p.profile, preserving every MP endpoint split.
func (p *TimeTableGHS) mergeEndpointsIntoProfile(ubCap int64, earlyAbort bool) (maxHeight, peakTime int64) {
	prof := p.profile[:0]
	prof = append(prof, profileSeg{start: math.MinInt64, height: 0})

	state := p.state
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
			curHeight += int64(state[scp[si].task].dem)
			si++
		}
		for ei < ne && ecp[ei].time == t {
			curHeight -= int64(state[ecp[ei].task].dem)
			ei++
		}

		if curHeight > maxHeight {
			maxHeight = curHeight
			peakTime = t
			if earlyAbort && curHeight > ubCap {
				p.profile = prof
				return maxHeight, peakTime
			}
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

// prepareByEST refreshes est keys in byEST[0..nUnfixedEST), stably moves
// newly fixed tasks into the trailed suffix without permuting [nUnfixed..n),
// and sorts the active prefix in ascending est order.
func (p *TimeTableGHS) prepareByEST(ctx *engine.PropagationContext) []taskTime {
	n := p.nUnfixedEST.Value()
	if n == 0 {
		return nil
	}
	state := p.state
	fixed := p.fixedScratch[:0]
	w := 0
	for r := range n {
		idx := p.byEST[r].task
		st := &state[idx]
		est := st.est
		lst := st.lst
		if p.hasSharedStarts {
			est = ctx.LowerBound(st.start)
			lst = ctx.UpperBound(st.start)
		}
		if est == lst {
			fixed = append(fixed, taskTime{time: int64(est), task: idx})
			continue
		}
		p.byEST[w] = taskTime{time: int64(est), task: idx}
		w++
	}
	if len(fixed) > 0 {
		copy(p.byEST[w:n], fixed)
		p.nUnfixedEST.Set(w)
		p.fixedScratch = fixed
	}
	active := p.byEST[:w]
	incrementalSortAsc(active)
	return active
}

// prepareByLCT refreshes lct = lst + dur keys in byLCT[0..nUnfixedLCT), stably
// moves newly fixed tasks into the trailed suffix, and sorts descending by lct.
func (p *TimeTableGHS) prepareByLCT(ctx *engine.PropagationContext) []taskTime {
	n := p.nUnfixedLCT.Value()
	if n == 0 {
		return nil
	}
	state := p.state
	fixed := p.fixedScratch[:0]
	w := 0
	for r := range n {
		idx := p.byLCT[r].task
		st := &state[idx]
		est := st.est
		lst := st.lst
		if p.hasSharedStarts {
			est = ctx.LowerBound(st.start)
			lst = ctx.UpperBound(st.start)
		}
		lct := int64(lst) + int64(st.dur)
		if est == lst {
			fixed = append(fixed, taskTime{time: lct, task: idx})
			continue
		}
		p.byLCT[w] = taskTime{time: lct, task: idx}
		w++
	}
	if len(fixed) > 0 {
		copy(p.byLCT[w:n], fixed)
		p.nUnfixedLCT.Set(w)
		p.fixedScratch = fixed
	}
	active := p.byLCT[:w]
	incrementalSortDesc(active)
	return active
}

// filterLowerBounds sweeps unfixed tasks in ascending est order against the
// sentinel-framed profile using a single monotone cursor, jumping lb(start_i)
// past each overloaded segment in O(1) with lifted explanations.
func (p *TimeTableGHS) filterLowerBounds(ctx *engine.PropagationContext, maxHeight, ubCap int64, ownMPChanged *bool) bool {
	active := p.prepareByEST(ctx)
	if len(active) == 0 {
		return true
	}

	state := p.state
	prof := p.profile
	endIdx := len(prof) - 2
	profileStart := prof[1].start
	profileEnd := prof[endIdx].start
	cursor := 1
	shared := p.hasSharedStarts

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
			if est < prof[cursor].start {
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

		for prof[cursor+1].start <= est {
			cursor++
		}

		if !p.filterTaskLBFrom(ctx, i, est, cursor, endIdx, ubCap, ownMPChanged) {
			return false
		}
	}
	return true
}

func (p *TimeTableGHS) filterDirtyLowerBounds(ctx *engine.PropagationContext, maxHeight, ubCap int64, ownMPChanged *bool) bool {
	if len(p.dirtyLB) == 0 {
		return true
	}
	if len(p.dirtyLB) > 8 {
		return p.filterLowerBounds(ctx, maxHeight, ubCap, ownMPChanged)
	}
	state := p.state
	prof := p.profile
	endIdx := len(prof) - 2
	profileStart := prof[1].start
	profileEnd := prof[endIdx].start
	shared := p.hasSharedStarts
	for _, i := range p.dirtyLB {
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
		k := firstSegEndingAfter(prof, est)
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
	prof := p.profile
	st := &p.state[i]
	startVar := st.start
	dur := int64(st.dur)
	dem := int64(st.dem)
	initEst := est
	oldLst := int64(st.profLst)
	oldEarliestEnd := int64(st.profEst) + dur
	hasMP := st.flags&flagProfHasMP != 0

	for j := startSeg; j < endIdx; j++ {
		rStart := prof[j].start
		if rStart >= est+dur {
			break
		}
		rHeight := prof[j].height
		if rHeight == 0 {
			continue
		}
		rEnd := prof[j+1].start
		if rEnd <= est {
			continue
		}
		if hasMP && est == initEst && rStart >= oldLst {
			break
		}

		// Exact because p.profile splits at every mandatory-part boundary, so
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

	state := p.state
	prof := p.profile
	endIdx := len(prof) - 2
	profileStart := prof[1].start
	profileEnd := prof[endIdx].start
	cursor := endIdx - 1
	shared := p.hasSharedStarts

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
			if lct > prof[cursor+1].start {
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

		for prof[cursor].start >= lct {
			cursor--
		}

		if !p.filterTaskUBFrom(ctx, i, lst, cursor, ubCap, ownMPChanged) {
			return false
		}
	}
	return true
}

func (p *TimeTableGHS) filterDirtyUpperBounds(ctx *engine.PropagationContext, maxHeight, ubCap int64, ownMPChanged *bool) bool {
	if len(p.dirtyUB) == 0 {
		return true
	}
	if len(p.dirtyUB) > 8 {
		return p.filterUpperBounds(ctx, maxHeight, ubCap, ownMPChanged)
	}
	state := p.state
	prof := p.profile
	profileStart := prof[1].start
	profileEnd := prof[len(prof)-2].start
	shared := p.hasSharedStarts
	for _, i := range p.dirtyUB {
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
		k := lastSegStartingBefore(prof, lst+dur)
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
	prof := p.profile
	st := &p.state[i]
	startVar := st.start
	dur := int64(st.dur)
	dem := int64(st.dem)
	initLst := lst
	oldLst := int64(st.profLst)
	oldEarliestEnd := int64(st.profEst) + dur
	hasMP := st.flags&flagProfHasMP != 0

	for j := startSeg; j >= 1; j-- {
		rEnd := prof[j+1].start
		if rEnd <= lst {
			break
		}
		rHeight := prof[j].height
		if rHeight == 0 {
			continue
		}
		rStart := prof[j].start
		if rStart >= lst+dur {
			continue
		}
		if hasMP && lst == oldLst && rEnd <= oldEarliestEnd {
			break
		}

		// Exact because p.profile splits at every mandatory-part boundary, so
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
	state := p.state
	prof := p.profile
	endIdx := len(prof) - 2
	for _, i := range p.mpTasks {
		st := &state[i]
		if st.flags&flagConstDem != 0 {
			continue
		}
		task := p.tasks[i]
		lbDem := int64(st.profDem)
		ubDem := int64(ctx.UpperBound(task.Demand))
		if ubDem <= lbDem || maxHeight-lbDem+ubDem <= ubCap {
			continue
		}
		mpStart := int64(st.profLst)
		mpEnd := int64(st.profEst) + int64(st.dur)
		k := firstSegEndingAfter(prof, mpStart)
		for j := k; j < endIdx; j++ {
			rStart := prof[j].start
			if rStart >= mpEnd {
				break
			}
			rHeight := prof[j].height
			if rHeight == 0 {
				continue
			}
			// Exact because p.profile splits at every mandatory-part boundary.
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
	var cover []int
	var sumOther int64
	if effOther > 0 {
		cover, sumOther = p.collectCoveringSubsetCached(taskIdx, segIdx, segStart, effOther-1)
	}
	slack := sumOther - effOther

	buf := p.reasonBuf[:0]
	buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
	if effOther > 0 {
		st := &p.state[taskIdx]
		if t < int64(st.initUB) {
			buf = append(buf, varLE64(st.start, t))
		}
		liftedStart := t - int64(st.dur) + 1
		if liftedStart > int64(st.initLB) {
			buf = append(buf, varGE64(st.start, liftedStart))
		}
		buf = p.appendCoveringTasks(buf, cover, t, t+1, slack)
	}
	p.reasonBuf = buf
	return buf
}

// buildOverloadReason builds a minimal pointwise conflict explanation at time t
// where a prefix of mandatory parts covering t already sums above ubCap.
func (p *TimeTableGHS) buildOverloadReason(t, ubCap int64) []engine.Predicate {
	cover, sumDem := p.collectCoveringSubset(excludeNone, t, ubCap)
	slack := sumDem - ubCap - 1

	buf := p.reasonBuf[:0]
	buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
	buf = p.appendCoveringTasks(buf, cover, t, t+1, slack)
	p.reasonBuf = buf
	return buf
}

// buildPeakReason explains [capacity >= maxHeight] using all mandatory parts
// covering peakTime.
func (p *TimeTableGHS) buildPeakReason(peakTime int64) []engine.Predicate {
	p.ensureSCPSynced()
	state := p.state
	cover := p.coverBuf[:0]
	for _, entry := range p.scp {
		if entry.time > peakTime {
			break
		}
		j := int(entry.task)
		st := &state[j]
		if peakTime < int64(st.profEst)+int64(st.dur) {
			cover = append(cover, j)
		}
	}
	p.coverBuf = cover

	buf := p.reasonBuf[:0]
	buf = p.appendCoveringTasks(buf, cover, peakTime, peakTime+1, 0)
	p.reasonBuf = buf
	return buf
}

// buildTaskFilterReason explains pushing task i past overloaded sub-interval
// [lo, hi) (either [start_i >= hi] when filterLB is true, or
// [start_i <= lo - dur_i] otherwise) using task i's lifted bound plus a minimal
// subset of other tasks covering all of [lo, hi) whose demands with task i exceed ubCap.
func (p *TimeTableGHS) buildTaskFilterReason(taskIdx, segIdx int, segStart, lo, hi, ubCap int64, filterLB bool) []engine.Predicate {
	st := &p.state[taskIdx]
	demI := int64(st.dem)
	cover, sumOther := p.collectCoveringSubsetCached(taskIdx, segIdx, segStart, ubCap-demI)
	slack := sumOther + demI - ubCap - 1

	buf := p.reasonBuf[:0]
	if filterLB {
		liftedStart := lo - int64(st.dur) + 1
		if liftedStart > int64(st.initLB) {
			buf = append(buf, varGE64(st.start, liftedStart))
		}
	} else if hi-1 < int64(st.initUB) {
		buf = append(buf, varLE64(st.start, hi-1))
	}

	buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
	buf, slack = p.appendLiftedDemand(buf, taskIdx, slack)
	buf = p.appendCoveringTasks(buf, cover, lo, hi, slack)
	p.reasonBuf = buf
	return buf
}

// collectCoveringSubsetCached returns a minimal subset of tasks (excluding
// excludeIdx) covering profile segment segIdx whose demands exceed threshold,
// caching the full segment cover once per profile version.
func (p *TimeTableGHS) collectCoveringSubsetCached(excludeIdx, segIdx int, segStart, threshold int64) ([]int, int64) {
	if segIdx < 0 || segIdx >= len(p.coverCacheStamp) {
		return p.collectCoveringSubset(excludeIdx, segStart, threshold)
	}
	state := p.state
	if p.coverCacheStamp[segIdx] != p.coverCacheGen {
		p.ensureSCPSynced()
		off := len(p.coverCacheData)
		for _, entry := range p.scp {
			if entry.time > segStart {
				break
			}
			j := entry.task
			st := &state[j]
			if segStart < int64(st.profEst)+int64(st.dur) {
				p.coverCacheData = append(p.coverCacheData, j)
			}
		}
		ln := len(p.coverCacheData) - off
		p.sortCoveringTasks(p.coverCacheData[off : off+ln])
		p.coverCacheOff[segIdx] = int32(off)
		p.coverCacheLen[segIdx] = int32(ln)
		p.coverCacheStamp[segIdx] = p.coverCacheGen
	}

	off := p.coverCacheOff[segIdx]
	cached := p.coverCacheData[off : off+p.coverCacheLen[segIdx]]
	cover := p.coverBuf[:0]
	var acc int64
	for _, j32 := range cached {
		j := int(j32)
		if j == excludeIdx {
			continue
		}
		cover = append(cover, j)
		acc += int64(state[j].profDem)
		if acc > threshold {
			break
		}
	}
	p.coverBuf = cover
	return cover, acc
}

// collectCoveringSubset gathers a minimal subset of mandatory-part tasks
// (excluding excludeIdx) covering time t whose demands strictly exceed
// threshold, preferring root-entailed tasks and larger demands first.
func (p *TimeTableGHS) collectCoveringSubset(excludeIdx int, t, threshold int64) ([]int, int64) {
	p.ensureSCPSynced()
	state := p.state
	startLen := len(p.coverCacheData)
	for _, entry := range p.scp {
		if entry.time > t {
			break
		}
		j := entry.task
		if int(j) == excludeIdx {
			continue
		}
		st := &state[j]
		if t < int64(st.profEst)+int64(st.dur) {
			p.coverCacheData = append(p.coverCacheData, j)
		}
	}
	all := p.coverCacheData[startLen:]
	p.sortCoveringTasks(all)

	cover := p.coverBuf[:0]
	var acc int64
	for _, j32 := range all {
		j := int(j32)
		cover = append(cover, j)
		acc += int64(state[j].profDem)
		if acc > threshold {
			break
		}
	}
	p.coverCacheData = p.coverCacheData[:startLen]
	p.coverBuf = cover
	return cover, acc
}

// sortCoveringTasks insertion-sorts covering task indices so root-entailed
// mandatory parts come first, then higher demand, then smaller task index.
func (p *TimeTableGHS) sortCoveringTasks(tasks []int32) {
	state := p.state
	for i := 1; i < len(tasks); i++ {
		key := tasks[i]
		keySt := &state[key]
		keyRoot := keySt.flags&flagProfRoot != 0
		keyDem := keySt.profDem
		j := i - 1
		for j >= 0 {
			cur := tasks[j]
			curSt := &state[cur]
			curRoot := curSt.flags&flagProfRoot != 0
			if curRoot && !keyRoot {
				break
			}
			if curRoot == keyRoot {
				curDem := curSt.profDem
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

func (p *TimeTableGHS) appendLiftedCapacity(
	buf []engine.Predicate,
	ubCap, slack int64,
) ([]engine.Predicate, int64) {
	if p.constCap {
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

func (p *TimeTableGHS) appendLiftedDemand(
	buf []engine.Predicate,
	idx int,
	slack int64,
) ([]engine.Predicate, int64) {
	st := &p.state[idx]
	if st.flags&flagConstDem != 0 {
		return buf, slack
	}
	lifted := int64(st.dem)
	initLB := int64(st.initDemLB)
	if slack > 0 && lifted > initLB {
		// Keep lifted demand >= 1 so the task remains strictly contributing.
		maxRelax := min(lifted-initLB, lifted-1)
		relax := min(slack, maxRelax)
		lifted -= relax
		slack -= relax
	}
	if lifted > initLB {
		buf = append(buf, varGE64(p.tasks[idx].Demand, lifted))
	}
	return buf, slack
}

// appendCoveringTasks appends lifted bounds asserting that each task in cover
// occupies the entire half-open interval [lo, hi) (with [lo, lo+1) pointwise).
func (p *TimeTableGHS) appendCoveringTasks(
	buf []engine.Predicate,
	cover []int,
	lo, hi, slack int64,
) []engine.Predicate {
	state := p.state
	constDem := p.constDemands
	for _, j := range cover {
		st := &state[j]
		if lo < int64(st.initUB) {
			buf = append(buf, varLE64(st.start, lo))
		}
		liftedStart := hi - int64(st.dur)
		if liftedStart > int64(st.initLB) {
			buf = append(buf, varGE64(st.start, liftedStart))
		}
		if !constDem {
			buf, slack = p.appendLiftedDemand(buf, j, slack)
		}
	}
	return buf
}

// firstSegEndingAfter returns the smallest index k in [1, len-2) with profile[k+1].start > t.
func firstSegEndingAfter(profile []profileSeg, t int64) int {
	lo, hi := 1, len(profile)-2
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if profile[mid+1].start > t {
			hi = mid
		} else {
			lo = mid + 1
		}
	}
	return lo
}

// lastSegStartingBefore returns the largest index k in [1, len-2) with profile[k].start < t
// (or 0 if all positive segments start at or after t).
func lastSegStartingBefore(profile []profileSeg, t int64) int {
	lo, hi := 1, len(profile)-2
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if profile[mid].start < t {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo - 1
}

// incrementalSortAsc sorts items in ascending time order using insertion sort
// for O(k) nearly-sorted updates, falling back to slices.SortFunc if shift work
// exceeds 4*len(items). Zero allocations in both paths.
func incrementalSortAsc(items []taskTime) {
	n := len(items)
	if n <= 1 {
		return
	}
	budget := 4 * n
	shifts := 0
	for i := 1; i < n; i++ {
		key := items[i]
		j := i - 1
		if items[j].time <= key.time {
			continue
		}
		for j >= 0 && items[j].time > key.time {
			items[j+1] = items[j]
			j--
			shifts++
			if shifts > budget {
				items[j+1] = key
				slices.SortFunc(items, cmpTaskTimeAsc)
				return
			}
		}
		items[j+1] = key
	}
}

// incrementalSortDesc sorts items in descending time order using insertion sort
// with a slices.SortFunc fallback if shift work exceeds 4*len(items).
func incrementalSortDesc(items []taskTime) {
	n := len(items)
	if n <= 1 {
		return
	}
	budget := 4 * n
	shifts := 0
	for i := 1; i < n; i++ {
		key := items[i]
		j := i - 1
		if items[j].time >= key.time {
			continue
		}
		for j >= 0 && items[j].time < key.time {
			items[j+1] = items[j]
			j--
			shifts++
			if shifts > budget {
				items[j+1] = key
				slices.SortFunc(items, cmpTaskTimeDesc)
				return
			}
		}
		items[j+1] = key
	}
}

func cmpTaskTimeAsc(a, b taskTime) int {
	return cmp.Compare(a.time, b.time)
}

func cmpTaskTimeDesc(a, b taskTime) int {
	return cmp.Compare(b.time, a.time)
}
