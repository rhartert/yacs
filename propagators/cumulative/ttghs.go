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

type deltaEvent struct {
	time  int64
	delta int64
}

type undoDelta struct {
	taskIdx     int32
	oldProfLst  int64
	oldProfEct  int64
	oldProfDem  int64
	start       int64
	end         int64
	delta       int64
	oldHasMP    bool
	addedMPTask bool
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
	tasks    []Task
	capacity engine.IntVar

	// Cached immutable initial bounds for omitting root-entailed predicates
	// and bounding capacity/demand slack lifting.
	initStartLB []int64
	initStartUB []int64
	initDemLB   []int64
	initCapUB   int64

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
	mpStamp  []uint32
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

	// Mandatory-part snapshot matching p.profile (updated only with profileEpoch).
	profLst   []int64
	profEct   []int64
	profDem   []int64
	profHasMP []bool

	// Tier-2 incremental forward delta-merge and shallow-backtrack undo log.
	undoLog        []undoDelta
	undoWatermark  engine.TrailedInt
	deltaTasks     []int
	deltaEvents    []deltaEvent
	profileScratch []profileSeg

	// Reusable per-Propagate scratch buffers (zero steady-state allocations).
	est         []int64
	lst         []int64
	earliestEnd []int64
	dem         []int64
	dirtyLB     []int
	dirtyUB     []int
	mpTasks     []int
	profile     []profileSeg // sentinel-framed: [(-∞,0), ..., (end,0), (+∞,0)]
	coverBuf    []int
	reasonBuf   []engine.Predicate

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
	p.initStartLB = make([]int64, n)
	p.initStartUB = make([]int64, n)
	p.initDemLB = make([]int64, n)
	p.est = make([]int64, n)
	p.lst = make([]int64, n)
	p.earliestEnd = make([]int64, n)
	p.dem = make([]int64, n)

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
		if !t.Demand.IsConst() {
			p.constDemands = false
		}
		p.initStartLB[i] = int64(ctx.InitLowerBound(t.Start))
		p.initStartUB[i] = int64(ctx.InitUpperBound(t.Start))
		initDem := int64(ctx.InitLowerBound(t.Demand))
		p.initDemLB[i] = initDem
		p.dem[i] = initDem
		if initDem > p.maxConstDem {
			p.maxConstDem = initDem
		}
	}

	p.scp = make([]taskTime, 0, n)
	p.ecp = make([]taskTime, 0, n)
	p.scpDirty = false
	p.mpStamp = make([]uint32, n)
	p.stampGen = 0
	maxProfCap := 2*n + 3 + profileBloatSlack
	p.coverCacheStamp = make([]uint32, maxProfCap)
	p.coverCacheOff = make([]int32, maxProfCap)
	p.coverCacheLen = make([]int32, maxProfCap)
	p.coverCacheData = make([]int32, 0, max(64, 8*n))
	p.coverCacheGen = 0
	p.byEST = make([]taskTime, n)
	p.byLCT = make([]taskTime, n)
	for i, t := range p.tasks {
		p.byEST[i] = taskTime{time: p.initStartLB[i], task: int32(i)}
		p.byLCT[i] = taskTime{time: p.initStartUB[i] + int64(t.Duration), task: int32(i)}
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
	p.profLst = make([]int64, n)
	p.profEct = make([]int64, n)
	p.profDem = make([]int64, n)
	p.profHasMP = make([]bool, n)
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
				// p.profile, p.mpTasks, and p.prof* rolled back in O(m).
				// Invalidate lastFilterEpoch without trailing so checkDirtyTasks
				// refreshes p.est/p.lst/p.dem for all active tasks.
				p.nextEpoch++
				p.lastFilterEpoch = p.nextEpoch
			} else {
				profileValid = false
			}
		}
	}

	if profileValid {
		deltaState, ok := p.checkDirtyTasks(ctx, ubCap)
		if !ok {
			return false
		}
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
		// With constant demands, tasks already past nUnfixedEST are fixed and
		// already reflected in p.profile.
		nActive := p.nUnfixedEST.Value()
		for r := range nActive {
			i := int(p.byEST[r].task)
			task := p.tasks[i]
			curEst := int64(ctx.LowerBound(task.Start))
			curLst := int64(ctx.UpperBound(task.Start))
			curEct := curEst + int64(task.Duration)
			dem := p.profDem[i]

			if dem > 0 && curLst < curEct {
				if !p.profHasMP[i] || curLst < p.profLst[i] || curEct > p.profEct[i] {
					if len(deltaTasks) >= deltaTaskThreshold {
						p.dirtyLB = dirtyLB
						p.dirtyUB = dirtyUB
						p.deltaTasks = deltaTasks
						return dirtyFullRebuild, true
					}
					deltaTasks = append(deltaTasks, i)
					ensureFilterBump()
					p.est[i] = curEst
					p.lst[i] = curLst
					p.earliestEnd[i] = curEct
					continue
				}
			}

			if curEst == curLst {
				continue
			}

			if !filterValid {
				ensureFilterBump()
				p.est[i] = curEst
				p.lst[i] = curLst
				p.earliestEnd[i] = curEct
				dirtyLB = append(dirtyLB, i)
				dirtyUB = append(dirtyUB, i)
				continue
			}
			if curEst != p.est[i] {
				ensureFilterBump()
				p.est[i] = curEst
				p.earliestEnd[i] = curEct
				dirtyLB = append(dirtyLB, i)
			}
			if curLst != p.lst[i] {
				ensureFilterBump()
				p.lst[i] = curLst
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

	// Variable demands: inspect every task because even fixed tasks can raise Demand.
	for i, task := range p.tasks {
		curEst := int64(ctx.LowerBound(task.Start))
		curLst := int64(ctx.UpperBound(task.Start))
		curEct := curEst + int64(task.Duration)
		curDem := int64(ctx.LowerBound(task.Demand))

		if curDem > 0 && curLst < curEct {
			if !p.profHasMP[i] || curLst < p.profLst[i] || curEct > p.profEct[i] || curDem > p.profDem[i] {
				if len(deltaTasks) >= deltaTaskThreshold || (!p.rootDemandChecked && curDem > ubCap) {
					overflowDelta = true
					break
				}
				deltaTasks = append(deltaTasks, i)
				ensureFilterBump()
				p.est[i] = curEst
				p.lst[i] = curLst
				p.earliestEnd[i] = curEct
				p.dem[i] = curDem
				if curDem > p.cachedMaxUnfixedDem && curEst != curLst {
					p.cachedMaxUnfixedDem = curDem
				}
				continue
			}
		}

		demChanged := !filterValid || curDem != p.dem[i]
		if demChanged {
			ensureFilterBump()
			p.dem[i] = curDem
			if curDem > p.cachedMaxUnfixedDem && curEst != curLst {
				p.cachedMaxUnfixedDem = curDem
			}
			if !p.rootDemandChecked && curDem > ubCap {
				overflowDelta = true
				break
			}
		}
		if curEst == curLst {
			continue
		}
		if !filterValid || curEst != p.est[i] || demChanged {
			ensureFilterBump()
			p.est[i] = curEst
			p.earliestEnd[i] = curEct
			dirtyLB = append(dirtyLB, i)
		}
		if !filterValid || curLst != p.lst[i] || demChanged {
			ensureFilterBump()
			p.lst[i] = curLst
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
		curLst := p.lst[i]
		curEct := p.earliestEnd[i]
		curDem := p.dem[i]
		if p.constDemands {
			curDem = p.profDem[i]
		}
		oldHasMP := p.profHasMP[i]
		oldLst := p.profLst[i]
		oldEct := p.profEct[i]
		oldDem := p.profDem[i]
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
				oldProfLst:  oldLst,
				oldProfEct:  oldEct,
				oldProfDem:  oldDem,
				start:       start,
				end:         end,
				delta:       delta,
				oldHasMP:    oldHasMP,
				addedMPTask: addedMP,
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

		p.profHasMP[i] = true
		p.profLst[i] = curLst
		p.profEct[i] = curEct
		p.profDem[i] = curDem
	}
	p.deltaEvents = evs

	if !p.rootDemandChecked {
		if !p.checkSingleTaskDemands(ctx, ubCap) {
			// Invalidate profileEpoch match since p.prof*/p.mpTasks were mutated.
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
		ti := int(u.taskIdx)
		p.profHasMP[ti] = u.oldHasMP
		p.profLst[ti] = u.oldProfLst
		p.profEct[ti] = u.oldProfEct
		p.profDem[ti] = u.oldProfDem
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

// mergeDeltaEvents linearly merges sorted delta events with sentinel-framed
// p.profile into p.profileScratch. On early overload abort, p.profile is left
// unmodified and overloaded=true is returned.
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

// buildProfile computes mandatory parts [lst_i, earliestEnd_i), incrementally
// updates persistent scp/ecp arrays, and merges them in O(k) linear time into
// a sentinel-framed profile. When p.rootDemandChecked is true, it aborts early
// as soon as curHeight > ubCap.
func (p *TimeTableGHS) buildProfile(ctx *engine.PropagationContext, ubCap int64) (maxHeight, peakTime, maxUnfixedDem int64) {
	p.mpTasks = p.mpTasks[:0]
	p.profile = p.profile[:0]

	p.stampGen++
	if p.stampGen == 0 {
		clear(p.mpStamp)
		p.stampGen = 1
	}
	gen := p.stampGen

	constDem := p.constDemands
	for i, t := range p.tasks {
		est := int64(ctx.LowerBound(t.Start))
		lst := int64(ctx.UpperBound(t.Start))
		earliestEnd := est + int64(t.Duration)
		dem := p.dem[i]
		if !constDem {
			dem = int64(ctx.LowerBound(t.Demand))
			p.dem[i] = dem
		}

		p.est[i] = est
		p.lst[i] = lst
		p.earliestEnd[i] = earliestEnd
		p.profLst[i] = lst
		p.profEct[i] = earliestEnd
		p.profDem[i] = dem

		if est != lst && dem > maxUnfixedDem {
			maxUnfixedDem = dem
		}
		if dem > 0 && lst < earliestEnd {
			p.profHasMP[i] = true
			p.mpTasks = append(p.mpTasks, i)
			p.mpStamp[i] = gen
		} else {
			p.profHasMP[i] = false
		}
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

// ensureSCPSynced lazily refreshes and sorts p.scp from p.mpTasks / p.profLst
// when incremental delta-merge or undo marked it dirty.
func (p *TimeTableGHS) ensureSCPSynced() {
	if !p.scpDirty {
		return
	}
	p.stampGen++
	if p.stampGen == 0 {
		clear(p.mpStamp)
		p.stampGen = 1
	}
	gen := p.stampGen
	for _, idx := range p.mpTasks {
		p.mpStamp[idx] = gen
	}
	keep := 0
	for _, entry := range p.scp {
		idx := entry.task
		if p.mpStamp[idx] == gen {
			p.scp[keep] = taskTime{time: p.profLst[idx], task: idx}
			keep++
		}
	}
	p.scp = p.scp[:keep]
	if len(p.scp) < len(p.mpTasks) {
		p.stampGen++
		if p.stampGen == 0 {
			clear(p.mpStamp)
			p.stampGen = 1
		}
		seenGen := p.stampGen
		for _, entry := range p.scp {
			p.mpStamp[entry.task] = seenGen
		}
		for _, idx := range p.mpTasks {
			if p.mpStamp[idx] != seenGen {
				p.scp = append(p.scp, taskTime{time: p.profLst[idx], task: int32(idx)})
			}
		}
	}
	incrementalSortAsc(p.scp)
	p.scpDirty = false
}

// syncSortedEndpoints compacts persistent scp/ecp to the tasks stamped with gen
// (preserving prior relative order), appends new MP tasks, and re-sorts
// adaptively in O(k) on nearly-sorted updates.
func (p *TimeTableGHS) syncSortedEndpoints(gen uint32) {
	keep := 0
	for _, entry := range p.scp {
		idx := entry.task
		if p.mpStamp[idx] == gen {
			p.scp[keep] = taskTime{time: p.lst[idx], task: idx}
			keep++
		}
	}
	p.scp = p.scp[:keep]

	keepE := 0
	for _, entry := range p.ecp {
		idx := entry.task
		if p.mpStamp[idx] == gen {
			p.ecp[keepE] = taskTime{time: p.earliestEnd[idx], task: idx}
			keepE++
		}
	}
	p.ecp = p.ecp[:keepE]

	if len(p.ecp) < len(p.mpTasks) {
		p.stampGen++
		if p.stampGen == 0 {
			clear(p.mpStamp)
			p.stampGen = 1
		}
		seenGen := p.stampGen
		for _, entry := range p.ecp {
			p.mpStamp[entry.task] = seenGen
		}
		for _, idx := range p.mpTasks {
			if p.mpStamp[idx] != seenGen {
				p.ecp = append(p.ecp, taskTime{time: p.earliestEnd[idx], task: int32(idx)})
			}
		}
	}
	if len(p.scp) < len(p.mpTasks) {
		p.stampGen++
		if p.stampGen == 0 {
			clear(p.mpStamp)
			p.stampGen = 1
		}
		seenGen := p.stampGen
		for _, entry := range p.scp {
			p.mpStamp[entry.task] = seenGen
		}
		for _, idx := range p.mpTasks {
			if p.mpStamp[idx] != seenGen {
				p.scp = append(p.scp, taskTime{time: p.lst[idx], task: int32(idx)})
			}
		}
	}

	incrementalSortAsc(p.scp)
	incrementalSortAsc(p.ecp)
}

// mergeEndpointsIntoProfile performs an O(k) two-list merge of sorted scp and
// ecp into the sentinel-framed p.profile, preserving every MP endpoint split.
func (p *TimeTableGHS) mergeEndpointsIntoProfile(ubCap int64, earlyAbort bool) (maxHeight, peakTime int64) {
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
	fixed := p.fixedScratch[:0]
	w := 0
	for r := range n {
		idx := p.byEST[r].task
		est := p.est[idx]
		lst := p.lst[idx]
		if p.hasSharedStarts {
			est = int64(ctx.LowerBound(p.tasks[idx].Start))
			lst = int64(ctx.UpperBound(p.tasks[idx].Start))
		}
		if est == lst {
			fixed = append(fixed, taskTime{time: est, task: idx})
			continue
		}
		p.byEST[w] = taskTime{time: est, task: idx}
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
	fixed := p.fixedScratch[:0]
	w := 0
	for r := range n {
		idx := p.byLCT[r].task
		est := p.est[idx]
		lst := p.lst[idx]
		if p.hasSharedStarts {
			est = int64(ctx.LowerBound(p.tasks[idx].Start))
			lst = int64(ctx.UpperBound(p.tasks[idx].Start))
		}
		lct := lst + int64(p.tasks[idx].Duration)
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

	prof := p.profile
	endIdx := len(prof) - 2
	profileStart := prof[1].start
	profileEnd := prof[endIdx].start
	cursor := 1
	shared := p.hasSharedStarts

	for _, entry := range active {
		i := int(entry.task)
		dem := p.dem[i]
		if dem <= 0 || maxHeight+dem <= ubCap {
			continue
		}

		est := entry.time
		task := p.tasks[i]
		dur := int64(task.Duration)
		if shared {
			est = int64(ctx.LowerBound(task.Start))
			if est == int64(ctx.UpperBound(task.Start)) {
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
	prof := p.profile
	endIdx := len(prof) - 2
	profileStart := prof[1].start
	profileEnd := prof[endIdx].start
	for _, i := range p.dirtyLB {
		dem := p.dem[i]
		if dem <= 0 || maxHeight+dem <= ubCap {
			continue
		}
		task := p.tasks[i]
		est := p.est[i]
		if p.hasSharedStarts {
			est = int64(ctx.LowerBound(task.Start))
			if est == int64(ctx.UpperBound(task.Start)) {
				continue
			}
		}
		dur := int64(task.Duration)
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
	task := p.tasks[i]
	dur := int64(task.Duration)
	dem := p.dem[i]
	initEst := est
	oldLst := p.profLst[i]
	oldEarliestEnd := p.profEct[i]
	hasMP := p.profHasMP[i]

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
		if !p.post(ctx, varGE64(task.Start, rEnd), reason) {
			return false
		}
		est = int64(ctx.LowerBound(task.Start))
		if (hasMP && est+dur > oldEarliestEnd) || (!hasMP && est+dur > p.lst[i]) {
			*ownMPChanged = true
		}
	}
	if est != initEst {
		p.est[i] = est
		p.earliestEnd[i] = est + dur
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

	prof := p.profile
	endIdx := len(prof) - 2
	profileStart := prof[1].start
	profileEnd := prof[endIdx].start
	cursor := endIdx - 1
	shared := p.hasSharedStarts

	for _, entry := range active {
		i := int(entry.task)
		dem := p.dem[i]
		if dem <= 0 || maxHeight+dem <= ubCap {
			continue
		}

		task := p.tasks[i]
		dur := int64(task.Duration)
		lct := entry.time
		lst := lct - dur
		if shared {
			lst = int64(ctx.UpperBound(task.Start))
			lct = lst + dur
			if int64(ctx.LowerBound(task.Start)) == lst {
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
	prof := p.profile
	profileStart := prof[1].start
	profileEnd := prof[len(prof)-2].start
	for _, i := range p.dirtyUB {
		dem := p.dem[i]
		if dem <= 0 || maxHeight+dem <= ubCap {
			continue
		}
		task := p.tasks[i]
		lst := p.lst[i]
		if p.hasSharedStarts {
			lst = int64(ctx.UpperBound(task.Start))
			if int64(ctx.LowerBound(task.Start)) == lst {
				continue
			}
		}
		dur := int64(task.Duration)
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
	task := p.tasks[i]
	dur := int64(task.Duration)
	dem := p.dem[i]
	initLst := lst
	oldLst := p.profLst[i]
	oldEarliestEnd := p.profEct[i]
	hasMP := p.profHasMP[i]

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
		if !p.post(ctx, varLE64(task.Start, rStart-dur), reason) {
			return false
		}
		lst = int64(ctx.UpperBound(task.Start))
		if (hasMP && lst < oldLst) || (!hasMP && lst < p.earliestEnd[i]) {
			*ownMPChanged = true
		}
	}
	if lst != initLst {
		p.lst[i] = lst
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
	prof := p.profile
	endIdx := len(prof) - 2
	for _, i := range p.mpTasks {
		task := p.tasks[i]
		if task.Demand.IsConst() {
			continue
		}
		lbDem := p.profDem[i]
		ubDem := int64(ctx.UpperBound(task.Demand))
		if ubDem <= lbDem || maxHeight-lbDem+ubDem <= ubCap {
			continue
		}
		mpStart := p.profLst[i]
		mpEnd := p.profEct[i]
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
		task := p.tasks[taskIdx]
		if t < p.initStartUB[taskIdx] {
			buf = append(buf, varLE64(task.Start, t))
		}
		liftedStart := t - int64(task.Duration) + 1
		if liftedStart > p.initStartLB[taskIdx] {
			buf = append(buf, varGE64(task.Start, liftedStart))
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
	cover := p.coverBuf[:0]
	for _, entry := range p.scp {
		if entry.time > peakTime {
			break
		}
		j := int(entry.task)
		if peakTime < p.profEct[j] {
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
	demI := p.dem[taskIdx]
	cover, sumOther := p.collectCoveringSubsetCached(taskIdx, segIdx, segStart, ubCap-demI)
	slack := sumOther + demI - ubCap - 1

	buf := p.reasonBuf[:0]
	task := p.tasks[taskIdx]
	if filterLB {
		liftedStart := lo - int64(task.Duration) + 1
		if liftedStart > p.initStartLB[taskIdx] {
			buf = append(buf, varGE64(task.Start, liftedStart))
		}
	} else if hi-1 < p.initStartUB[taskIdx] {
		buf = append(buf, varLE64(task.Start, hi-1))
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
	if p.coverCacheStamp[segIdx] != p.coverCacheGen {
		p.ensureSCPSynced()
		off := len(p.coverCacheData)
		for _, entry := range p.scp {
			if entry.time > segStart {
				break
			}
			j := entry.task
			if segStart < p.profEct[j] {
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
		acc += p.profDem[j]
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
	startLen := len(p.coverCacheData)
	for _, entry := range p.scp {
		if entry.time > t {
			break
		}
		j := entry.task
		if int(j) == excludeIdx {
			continue
		}
		if t < p.profEct[j] {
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
		acc += p.profDem[j]
		if acc > threshold {
			break
		}
	}
	p.coverCacheData = p.coverCacheData[:startLen]
	p.coverBuf = cover
	return cover, acc
}

func (p *TimeTableGHS) isRootEntailedMP(j int) bool {
	return p.profLst[j] == p.initStartUB[j] &&
		p.profEct[j] == p.initStartLB[j]+int64(p.tasks[j].Duration) &&
		p.profDem[j] == p.initDemLB[j]
}

// sortCoveringTasks insertion-sorts covering task indices so root-entailed
// mandatory parts come first, then higher demand, then smaller task index.
func (p *TimeTableGHS) sortCoveringTasks(tasks []int32) {
	for i := 1; i < len(tasks); i++ {
		key := tasks[i]
		keyRoot := p.isRootEntailedMP(int(key))
		keyDem := p.profDem[key]
		j := i - 1
		for j >= 0 {
			cur := tasks[j]
			curRoot := p.isRootEntailedMP(int(cur))
			if curRoot && !keyRoot {
				break
			}
			if curRoot == keyRoot {
				curDem := p.profDem[cur]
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

func (p *TimeTableGHS) appendLiftedDemand(
	buf []engine.Predicate,
	idx int,
	slack int64,
) ([]engine.Predicate, int64) {
	task := p.tasks[idx]
	if task.Demand.IsConst() {
		return buf, slack
	}
	lifted := p.dem[idx]
	initLB := p.initDemLB[idx]
	if slack > 0 && lifted > initLB {
		// Keep lifted demand >= 1 so the task remains strictly contributing.
		maxRelax := min(lifted-initLB, lifted-1)
		relax := min(slack, maxRelax)
		lifted -= relax
		slack -= relax
	}
	if lifted > initLB {
		buf = append(buf, varGE64(task.Demand, lifted))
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
	for _, j := range cover {
		tj := p.tasks[j]
		if lo < p.initStartUB[j] {
			buf = append(buf, varLE64(tj.Start, lo))
		}
		liftedStart := hi - int64(tj.Duration)
		if liftedStart > p.initStartLB[j] {
			buf = append(buf, varGE64(tj.Start, liftedStart))
		}
		buf, slack = p.appendLiftedDemand(buf, j, slack)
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
