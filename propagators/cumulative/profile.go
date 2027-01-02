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

type syncStatus uint8

const (
	syncClean syncStatus = iota
	syncNoMPChange
	syncSmallDelta
	syncRebuilt
	syncOverload
)

type dirtyResult uint8

const (
	dirtyNoMPChange dirtyResult = iota
	dirtySmallMPDelta
	dirtyFullRebuild
)

// profileDebug holds optional test-only hooks invoked by Profile during
// single-task demand checks, profile syncs, and postings (nil in production).
type profileDebug struct {
	onProfile  func(maxHeight, peakTime int64)
	onPost     func(pred engine.Predicate, reason []engine.Predicate)
	onConflict func(reason []engine.Predicate)
}

// profileCursor tracks the last trail position, capacity upper bound, and
// Profile version observed by a single propagator sharing a Profile.
type profileCursor struct {
	lastTrailLen int
	lastUbCap    int64
	lastVersion  uint64
}

func (c *profileCursor) reset(initCapUB int64) {
	c.lastTrailLen = -1
	c.lastUbCap = initCapUB
	c.lastVersion = 0
}

type profilePrep struct {
	ubCap      int64
	useDirty   bool
	peakPosted bool
	skip       bool
}

// Profile maintains an incremental, sentinel-framed mandatory-part resource
// profile and lifted cover cache for a single cumulative resource. It can be
// shared across propagators on the same solver (for example TimeTableGHS and
// TimeTableDisjunctive) while each propagator keeps its own filtering epochs.
type Profile struct {
	// Hot fields checked on every wakeup and sweep (packed together at struct head).
	state               []taskState
	segs                []profileSeg // sentinel-framed: [(-∞,0), ..., (end,0), (+∞,0)]
	hasSharedStarts     bool
	constCap            bool
	constDemands        bool
	rootDemandChecked   bool
	lastSyncTrailLen    int
	version             uint64
	profileEpoch        engine.TrailedUint64
	lastProfileEpoch    uint64
	snapshotEpoch       engine.TrailedUint64
	lastSnapshotEpoch   uint64
	undoWatermark       engine.TrailedInt
	undoLog             []undoDelta
	cachedMaxHeight     int64
	cachedPeakTime      int64
	cachedUbCap         int64
	cachedMaxUnfixedDem int64
	byEST               []taskTime
	nUnfixedEST         engine.TrailedInt
	dirtyLB             []int
	dirtyUB             []int
	mpTasks             []int

	// Problem definition and endpoint/delta scratch buffers.
	tasks       []Task
	capacity    engine.IntVar
	scp         []taskTime // sorted by ascending lst
	ecp         []taskTime // sorted by ascending earliestEnd
	scpDirty    bool
	stampGen    uint32
	nextEpoch   uint64
	deltaTasks  []int
	deltaEvents []deltaEvent
	coverBuf    []int
	reasonBuf   []engine.Predicate

	// Cold Init metadata, explanation cover cache, and auxiliary scratch buffers.
	initialized     bool
	trail           *engine.Trail
	initCapUB       int64
	maxConstDem     int64
	coverCacheStamp []uint32
	coverCacheOff   []int32
	coverCacheLen   []int32
	coverCacheData  []int32
	coverCacheGen   uint32
	profileScratch  []profileSeg
	fixedScratch    []taskTime
}

// NewProfile constructs a reusable per-resource mandatory-part profile over a
// copy of tasks and capacity.
func NewProfile(tasks []Task, capacity engine.IntVar) *Profile {
	cp := make([]Task, len(tasks))
	copy(cp, tasks)
	return &Profile{
		tasks:    cp,
		capacity: capacity,
	}
}

// Init validates durations, removes inert tasks, caches immutable root bounds,
// and allocates reusable buffers. It is idempotent when called by multiple
// propagators attached to the same engine.Solver.
func (p *Profile) Init(ctx *engine.InitContext) error {
	if p.initialized {
		if ctx.Trail() != p.trail {
			return errors.New("cumulative: Profile cannot be shared across different solvers")
		}
		return nil
	}

	active := p.tasks[:0]
	for _, t := range p.tasks {
		if t.Duration < 0 {
			return errors.New("cumulative: task duration must be non-negative")
		}
		if t.Duration == 0 || ctx.InitUpperBound(t.Demand) <= 0 {
			continue
		}
		active = append(active, t)
	}
	p.tasks = active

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
	for i := range p.state {
		st := &p.state[i]
		p.byEST[i] = taskTime{time: int64(st.initLB), task: int32(i)}
	}
	p.nUnfixedEST = engine.NewTrailedInt(ctx.Trail(), n)
	p.fixedScratch = make([]taskTime, 0, n)
	p.nextEpoch = 0
	p.profileEpoch = engine.NewTrailedUint64(ctx.Trail(), 0)
	p.lastProfileEpoch = 1 // deliberately != 0 so first sync builds profile
	p.snapshotEpoch = engine.NewTrailedUint64(ctx.Trail(), 0)
	p.lastSnapshotEpoch = 1
	p.lastSyncTrailLen = -1
	p.version = 0
	p.undoLog = make([]undoDelta, 0, 32)
	p.undoWatermark = engine.NewTrailedInt(ctx.Trail(), 0)
	p.deltaTasks = make([]int, 0, deltaTaskThreshold+1)
	p.deltaEvents = make([]deltaEvent, 0, maxDeltaEvents)
	p.profileScratch = make([]profileSeg, 0, 2*n+3)
	p.dirtyLB = make([]int, 0, n)
	p.dirtyUB = make([]int, 0, n)
	p.mpTasks = make([]int, 0, n)
	p.segs = make([]profileSeg, 0, 2*n+3)
	p.coverBuf = make([]int, 0, n)
	p.reasonBuf = make([]engine.Predicate, 0, 3*n+3)
	p.trail = ctx.Trail()
	p.initialized = true
	return nil
}

// RegisterWatches subscribes the calling propagator to capacity upper bounds,
// task start bounds, and task demand lower bounds.
func (p *Profile) RegisterWatches(ctx *engine.InitContext) {
	ctx.WatchUpperBound(p.capacity)
	for i := range p.tasks {
		t := p.tasks[i]
		ctx.WatchBounds(t.Start)
		// WatchLowerBound suffices for variable demand UB filtering because a
		// pure upper-bound decrease cannot violate effOther + ubDem <= ubCap if
		// it did not already violate it when effOther or ubCap last tightened.
		ctx.WatchLowerBound(t.Demand)
	}
}

func (p *Profile) post(ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate, dbg *profileDebug) bool {
	if dbg != nil && dbg.onPost != nil {
		dbg.onPost(pred, reason)
	}
	return ctx.Post(pred, reason)
}

func (p *Profile) conflict(ctx *engine.PropagationContext, reason []engine.Predicate, dbg *profileDebug) bool {
	if dbg != nil && dbg.onConflict != nil {
		dbg.onConflict(reason)
	}
	return ctx.Conflict(reason)
}

// prepare runs the shared wakeup check, enforces capacity >= 0, synchronizes
// the mandatory-part profile, checks single-task and pointwise overloads, and
// tightens capacity lower bound from the profile peak. Callers sharing p keep
// their own profileCursor so sibling syncs cannot mask updates.
func (p *Profile) prepare(ctx *engine.PropagationContext, cur *profileCursor, dbg *profileDebug) (profilePrep, bool) {
	trailLen := ctx.TrailLen()
	if !p.hasSharedStarts &&
		cur.lastTrailLen >= 0 &&
		trailLen == cur.lastTrailLen &&
		cur.lastVersion == p.version &&
		p.lastSyncTrailLen == trailLen &&
		p.profileEpoch.Value() == p.lastProfileEpoch &&
		p.snapshotEpoch.Value() == p.lastSnapshotEpoch &&
		p.undoWatermark.Value() == len(p.undoLog) {
		if dbg != nil && dbg.onProfile != nil {
			dbg.onProfile(p.cachedMaxHeight, p.cachedPeakTime)
		}
		return profilePrep{skip: true}, true
	}

	if ctx.LowerBound(p.capacity) < 0 {
		if !p.post(ctx, varGE64(p.capacity, 0), nil, dbg) {
			return profilePrep{}, false
		}
	}

	ubCap := int64(ctx.UpperBound(p.capacity))
	if p.constCap && p.constDemands && !p.rootDemandChecked {
		if !p.checkSingleTaskDemands(ctx, ubCap, dbg) {
			return profilePrep{}, false
		}
		p.rootDemandChecked = true
	}

	prevVer := p.version
	status, ok := p.sync(ctx, ubCap, dbg)
	externalChange := prevVer != cur.lastVersion
	// Update cur.lastVersion before early conflict returns so backtracking
	// never triggers a spurious externalChange mismatch.
	cur.lastVersion = p.version
	if !ok {
		return profilePrep{}, false
	}

	if status == syncOverload {
		return profilePrep{}, p.conflict(ctx, p.buildOverloadReason(p.cachedPeakTime, ubCap), dbg)
	}

	if !p.rootDemandChecked {
		if !p.checkSingleTaskDemands(ctx, ubCap, dbg) {
			return profilePrep{}, false
		}
	}

	maxHeight := p.cachedMaxHeight
	peakTime := p.cachedPeakTime
	if dbg != nil && dbg.onProfile != nil {
		dbg.onProfile(maxHeight, peakTime)
	}

	if maxHeight > ubCap {
		return profilePrep{}, p.conflict(ctx, p.buildOverloadReason(peakTime, ubCap), dbg)
	}

	peakPosted := false
	if len(p.segs) > 0 && maxHeight > int64(ctx.LowerBound(p.capacity)) && (status == syncRebuilt || !p.constCap) {
		if !p.post(ctx, varGE64(p.capacity, maxHeight), p.buildPeakReason(peakTime), dbg) {
			return profilePrep{}, false
		}
		peakPosted = true
	}

	capTightened := ubCap < cur.lastUbCap
	return profilePrep{
		ubCap:      ubCap,
		useDirty:   status == syncNoMPChange && !externalChange && !capTightened,
		peakPosted: peakPosted,
	}, true
}

// finish records the propagator's post-filtering cursor state and marks p
// clean for the current trail length only when no bounds were posted.
func (p *Profile) finish(ctx *engine.PropagationContext, cur *profileCursor, ubCap int64, changed bool) {
	cur.lastVersion = p.version
	cur.lastUbCap = ubCap
	if !p.hasSharedStarts && !changed {
		p.markClean(ctx)
		cur.lastTrailLen = ctx.TrailLen()
	} else {
		p.invalidateClean()
		cur.lastTrailLen = -1
	}
}

func (p *Profile) noteTaskBoundChanged(cur *profileCursor) {
	p.version++
	cur.lastVersion = p.version
}

func (p *Profile) isClean(ctx *engine.PropagationContext) bool {
	return !p.hasSharedStarts &&
		p.lastSyncTrailLen >= 0 &&
		ctx.TrailLen() == p.lastSyncTrailLen &&
		p.profileEpoch.Value() == p.lastProfileEpoch &&
		p.snapshotEpoch.Value() == p.lastSnapshotEpoch &&
		p.undoWatermark.Value() == len(p.undoLog)
}

func (p *Profile) markClean(ctx *engine.PropagationContext) {
	if !p.hasSharedStarts {
		p.lastSyncTrailLen = ctx.TrailLen()
	}
}

func (p *Profile) invalidateClean() {
	p.lastSyncTrailLen = -1
}

// sync updates task bounds and the mandatory-part profile to match ctx.
// Callers must check ok == false (a conflict posted by single-task demand
// checks) before inspecting status.
func (p *Profile) sync(ctx *engine.PropagationContext, ubCap int64, dbg *profileDebug) (status syncStatus, ok bool) {
	if p.isClean(ctx) {
		return syncClean, true
	}
	p.lastSyncTrailLen = -1

	profileValid := p.profileEpoch.Value() == p.lastProfileEpoch
	if profileValid {
		if pendingUndo := len(p.undoLog) - p.undoWatermark.Value(); pendingUndo > 0 {
			if pendingUndo <= undoDeltaThreshold && p.undoProfileDeltas(pendingUndo) {
				// p.segs, p.mpTasks, and prof* rolled back in O(m).
				// Invalidate lastSnapshotEpoch without trailing so checkDirtyTasks
				// refreshes est/lst/dem for all active tasks.
				p.nextEpoch++
				p.lastSnapshotEpoch = p.nextEpoch
				p.version++
			} else {
				profileValid = false
			}
		}
	}

	if profileValid {
		deltaState := p.checkDirtyTasks(ctx, ubCap)
		switch deltaState {
		case dirtyNoMPChange:
			if ubCap < p.cachedUbCap && p.cachedMaxHeight <= ubCap && len(p.segs) > 0 {
				p.undoLog = p.undoLog[:0]
				p.undoWatermark.Set(0)
				p.cachedUbCap = ubCap
				p.bumpProfileEpoch()
				p.version++
			}
			return syncNoMPChange, true
		case dirtySmallMPDelta:
			if ubCap == p.cachedUbCap &&
				len(p.segs) > 0 &&
				len(p.segs) <= 2*len(p.mpTasks)+profileBloatSlack {
				return p.applyForwardDeltas(ctx, ubCap, dbg)
			}
		}
	}

	p.undoLog = p.undoLog[:0]
	p.undoWatermark.Set(0)
	maxHeight, peakTime, maxUnfixedDem := p.buildProfile(ctx, ubCap)
	p.recordProfileSnapshot(ubCap, maxHeight, peakTime, maxUnfixedDem)
	return syncRebuilt, true
}

func (p *Profile) bumpProfileEpoch() {
	p.nextEpoch++
	p.lastProfileEpoch = p.nextEpoch
	p.profileEpoch.Set(p.nextEpoch)
	p.lastSnapshotEpoch = p.nextEpoch
	p.snapshotEpoch.Set(p.nextEpoch)
}

func (p *Profile) bumpSnapshotEpoch() {
	p.nextEpoch++
	p.lastSnapshotEpoch = p.nextEpoch
	p.snapshotEpoch.Set(p.nextEpoch)
}

func (p *Profile) nextStampGen() uint32 {
	p.stampGen++
	if p.stampGen == 0 {
		for i := range p.state {
			p.state[i].mpStamp = 0
		}
		p.stampGen = 1
	}
	return p.stampGen
}

func (p *Profile) recordProfileSnapshot(
	ubCap, maxHeight, peakTime, maxUnfixedDem int64,
) {
	p.cachedUbCap = ubCap
	p.cachedMaxHeight = maxHeight
	p.cachedPeakTime = peakTime
	p.cachedMaxUnfixedDem = maxUnfixedDem
	p.lastSyncTrailLen = -1
	p.bumpProfileEpoch()
	p.version++
}

// checkDirtyTasks scans active tasks when p.segs is still valid for the
// current branch. It collects up to deltaTaskThreshold tasks with new/extended
// MPs in p.deltaTasks; when no MP changed, p.dirtyLB and p.dirtyUB hold the
// tasks whose bounds tightened (or all unfixed tasks if snapshotEpoch rolled back).
func (p *Profile) checkDirtyTasks(ctx *engine.PropagationContext, ubCap int64) dirtyResult {
	dirtyLB := p.dirtyLB[:0]
	dirtyUB := p.dirtyUB[:0]
	deltaTasks := p.deltaTasks[:0]
	overflowDelta := false
	stateChanged := false
	snapshotValid := p.snapshotEpoch.Value() == p.lastSnapshotEpoch
	bumpedSnapshot := !snapshotValid
	if !snapshotValid {
		p.bumpSnapshotEpoch()
		stateChanged = true
	}
	ensureSnapshotBump := func() {
		stateChanged = true
		if !bumpedSnapshot {
			p.bumpSnapshotEpoch()
			bumpedSnapshot = true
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
						overflowDelta = true
						break
					}
					deltaTasks = append(deltaTasks, i)
					ensureSnapshotBump()
					st.est = curEst
					st.lst = curLst
					continue
				}
			}
			if curEst == curLst {
				continue
			}
			if !snapshotValid {
				ensureSnapshotBump()
				st.est = curEst
				st.lst = curLst
				dirtyLB = append(dirtyLB, i)
				dirtyUB = append(dirtyUB, i)
				continue
			}
			if curEst != st.est {
				ensureSnapshotBump()
				st.est = curEst
				dirtyLB = append(dirtyLB, i)
			}
			if curLst != st.lst {
				ensureSnapshotBump()
				st.lst = curLst
				dirtyUB = append(dirtyUB, i)
			}
		}
	} else {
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
					ensureSnapshotBump()
					st.est = curEst
					st.lst = curLst
					st.dem = curDem
					if int64(curDem) > p.cachedMaxUnfixedDem && curEst != curLst {
						p.cachedMaxUnfixedDem = int64(curDem)
					}
					continue
				}
			}
			demChanged := !snapshotValid || curDem != st.dem
			if demChanged {
				ensureSnapshotBump()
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
			if !snapshotValid || curEst != st.est || demChanged {
				ensureSnapshotBump()
				st.est = curEst
				dirtyLB = append(dirtyLB, i)
			}
			if !snapshotValid || curLst != st.lst || demChanged {
				ensureSnapshotBump()
				st.lst = curLst
				dirtyUB = append(dirtyUB, i)
			}
		}
	}
	p.dirtyLB = dirtyLB
	p.dirtyUB = dirtyUB
	p.deltaTasks = deltaTasks
	if stateChanged {
		p.version++
	}
	if overflowDelta {
		return dirtyFullRebuild
	}
	if len(deltaTasks) == 0 {
		return dirtyNoMPChange
	}
	return dirtySmallMPDelta
}

// applyForwardDeltas merges the small batch of MP additions in p.deltaTasks
// directly into p.segs in O(m) time, recording reversible entries in p.undoLog
// so shallow backtracks also avoid full rebuilds.
func (p *Profile) applyForwardDeltas(ctx *engine.PropagationContext, ubCap int64, dbg *profileDebug) (syncStatus, bool) {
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
		if !p.checkSingleTaskDemands(ctx, ubCap, dbg) {
			// Invalidate profileEpoch match since prof*/mpTasks were mutated.
			p.nextEpoch++
			p.lastProfileEpoch = p.nextEpoch
			p.version++
			return syncRebuilt, false
		}
	}

	sortDeltaEventsAsc(evs)
	p.scpDirty = true
	p.resetCoverCache()
	maxHeight, peakTime, overloaded := p.mergeDeltaEvents(evs, ubCap, p.rootDemandChecked)
	if overloaded {
		p.cachedMaxHeight = maxHeight
		p.cachedPeakTime = peakTime
		p.lastSyncTrailLen = -1
		if dbg != nil && dbg.onProfile != nil {
			dbg.onProfile(maxHeight, peakTime)
		}
		// Early abort leaves p.segs incomplete, so invalidate profileEpoch for
		// clean rebuild after backtrack.
		p.nextEpoch++
		p.lastProfileEpoch = p.nextEpoch
		p.version++
		return syncOverload, true
	}

	p.undoWatermark.Set(len(p.undoLog))
	p.cachedMaxHeight = maxHeight
	p.cachedPeakTime = peakTime
	p.lastSyncTrailLen = -1
	p.version++
	return syncSmallDelta, true
}

// undoProfileDeltas pops the top count entries from p.undoLog (LIFO), restores
// per-task prof* snapshots and p.mpTasks, and merges their negated deltas into
// p.segs in O(m). Returns false if the profile should fall back to rebuild.
func (p *Profile) undoProfileDeltas(count int) bool {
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
	p.lastSyncTrailLen = -1
	p.scpDirty = true
	p.resetCoverCache()
	return len(p.segs) <= 2*len(p.mpTasks)+profileBloatSlack
}

func (p *Profile) mergeDeltaEvents(
	deltas []deltaEvent,
	ubCap int64,
	earlyAbort bool,
) (maxHeight, peakTime int64, overloaded bool) {
	prof := p.segs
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
		p.segs = dst[:0]
		p.profileScratch = prof
		return 0, 0, false
	}
	dst = append(dst, profileSeg{start: math.MaxInt64, height: 0})
	p.segs = dst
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

// checkSingleTaskDemands catches individual task demand overloads (dem_i > ubCap)
// and tightens lb(capacity) >= dem_i even when no task has a mandatory part yet,
// since every active task (dur >= 1) executes at t = start_i.
func (p *Profile) checkSingleTaskDemands(ctx *engine.PropagationContext, ubCap int64, dbg *profileDebug) bool {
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
			return p.conflict(ctx, buf, dbg)
		}
		if dem > lbCap {
			buf := p.reasonBuf[:0]
			if st.flags&flagConstDem == 0 && st.dem > st.initDemLB {
				buf = append(buf, varGE64(p.tasks[i].Demand, dem))
			}
			p.reasonBuf = buf
			if !p.post(ctx, varGE64(p.capacity, dem), buf, dbg) {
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
func (p *Profile) buildProfile(ctx *engine.PropagationContext, ubCap int64) (maxHeight, peakTime, maxUnfixedDem int64) {
	p.mpTasks = p.mpTasks[:0]
	p.segs = p.segs[:0]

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

func (p *Profile) resetCoverCache() {
	p.coverCacheGen++
	if p.coverCacheGen == 0 {
		clear(p.coverCacheStamp)
		p.coverCacheGen = 1
	}
	p.coverCacheData = p.coverCacheData[:0]
}

// ensureSCPSynced lazily refreshes and sorts p.scp from p.mpTasks / profLst
// when incremental delta-merge or undo marked it dirty.
func (p *Profile) ensureSCPSynced() {
	if !p.scpDirty {
		return
	}
	gen := p.nextStampGen()
	state := p.state
	for _, idx := range p.mpTasks {
		state[idx].mpStamp = gen
	}
	scp := p.compactEndpoints(p.scp, gen, false, true)
	p.scp = p.appendMissingAndSortEndpoints(scp, false, true)
	p.scpDirty = false
}

// syncSortedEndpoints compacts persistent scp/ecp to the tasks stamped with gen
// (preserving prior relative order), appends new MP tasks, and re-sorts
// adaptively in O(k) on nearly-sorted updates.
func (p *Profile) syncSortedEndpoints(gen uint32) {
	scp := p.compactEndpoints(p.scp, gen, false, false)
	ecp := p.compactEndpoints(p.ecp, gen, true, false)
	p.ecp = p.appendMissingAndSortEndpoints(ecp, true, false)
	p.scp = p.appendMissingAndSortEndpoints(scp, false, false)
}

func (p *Profile) compactEndpoints(items []taskTime, gen uint32, endTime, fromProf bool) []taskTime {
	state := p.state
	keep := 0
	for _, entry := range items {
		idx := entry.task
		st := &state[idx]
		if st.mpStamp != gen {
			continue
		}
		items[keep] = taskTime{time: taskEndpointTime(st, endTime, fromProf), task: idx}
		keep++
	}
	return items[:keep]
}

func (p *Profile) appendMissingAndSortEndpoints(items []taskTime, endTime, fromProf bool) []taskTime {
	if len(items) < len(p.mpTasks) {
		state := p.state
		seenGen := p.nextStampGen()
		for _, entry := range items {
			state[entry.task].mpStamp = seenGen
		}
		for _, idx := range p.mpTasks {
			st := &state[idx]
			if st.mpStamp != seenGen {
				items = append(items, taskTime{time: taskEndpointTime(st, endTime, fromProf), task: int32(idx)})
			}
		}
	}
	incrementalSortAsc(items)
	return items
}

func taskEndpointTime(st *taskState, endTime, fromProf bool) int64 {
	if endTime {
		if fromProf {
			return int64(st.profEst) + int64(st.dur)
		}
		return int64(st.est) + int64(st.dur)
	}
	if fromProf {
		return int64(st.profLst)
	}
	return int64(st.lst)
}

// mergeEndpointsIntoProfile performs an O(k) two-list merge of sorted scp and
// ecp into the sentinel-framed p.segs, preserving every MP endpoint split.
func (p *Profile) mergeEndpointsIntoProfile(ubCap int64, earlyAbort bool) (maxHeight, peakTime int64) {
	prof := p.segs[:0]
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
				p.segs = prof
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
	p.segs = prof
	return maxHeight, peakTime
}

// compactUnfixedOrder refreshes keys in order[0..nUnfixed), stably moves newly
// fixed tasks into the trailed suffix without permuting [nUnfixed..n), and
// sorts the active prefix ascending by est (or descending by lct when byLCT is true).
func (p *Profile) compactUnfixedOrder(
	ctx *engine.PropagationContext,
	order []taskTime,
	nUnfixed *engine.TrailedInt,
	byLCT bool,
) []taskTime {
	n := nUnfixed.Value()
	if n == 0 {
		return nil
	}
	state := p.state
	fixed := p.fixedScratch[:0]
	w := 0
	for r := range n {
		idx := order[r].task
		st := &state[idx]
		est := st.est
		lst := st.lst
		if p.hasSharedStarts {
			est = ctx.LowerBound(st.start)
			lst = ctx.UpperBound(st.start)
		}
		key := int64(est)
		if byLCT {
			key = int64(lst) + int64(st.dur)
		}
		if est == lst {
			fixed = append(fixed, taskTime{time: key, task: idx})
			continue
		}
		order[w] = taskTime{time: key, task: idx}
		w++
	}
	if len(fixed) > 0 {
		copy(order[w:n], fixed)
		nUnfixed.Set(w)
		p.fixedScratch = fixed
	}
	active := order[:w]
	if byLCT {
		incrementalSortDesc(active)
	} else {
		incrementalSortAsc(active)
	}
	return active
}

func (p *Profile) prepareByEST(ctx *engine.PropagationContext) []taskTime {
	return p.compactUnfixedOrder(ctx, p.byEST, &p.nUnfixedEST, false)
}

func (p *Profile) heightAt(t int64) int64 {
	segs := p.segs
	if len(segs) < 3 {
		return 0
	}
	if t < segs[1].start || t >= segs[len(segs)-2].start {
		return 0
	}
	return segs[firstSegEndingAfter(segs, t)].height
}

func (p *Profile) minHeightClosed(a, b int64) int64 {
	segs := p.segs
	if len(segs) < 3 {
		return 0
	}
	endIdx := len(segs) - 2
	if a < segs[1].start || b >= segs[endIdx].start {
		return 0
	}
	k := firstSegEndingAfter(segs, a)
	minH := segs[k].height
	if minH == 0 {
		return 0
	}
	for k++; k < endIdx && segs[k].start <= b; k++ {
		if segs[k].height < minH {
			minH = segs[k].height
			if minH == 0 {
				return 0
			}
		}
	}
	return minH
}

// minHeightClosedAbove returns the exact minimum profile height over [a, b]
// when it strictly exceeds floor, or (0, false) as soon as any point in [a, b]
// has height <= floor (requires floor >= 0).
func (p *Profile) minHeightClosedAbove(a, b, floor int64) (int64, bool) {
	segs := p.segs
	if len(segs) < 3 {
		return 0, false
	}
	endIdx := len(segs) - 2
	if a < segs[1].start || b >= segs[endIdx].start {
		return 0, false
	}
	k := firstSegEndingAfter(segs, a)
	minH := segs[k].height
	if minH <= floor {
		return 0, false
	}
	for k++; k < endIdx && segs[k].start <= b; k++ {
		if segs[k].height < minH {
			minH = segs[k].height
			if minH <= floor {
				return 0, false
			}
		}
	}
	return minH, true
}

// buildOverloadReason builds a minimal pointwise conflict explanation at time t
// where a prefix of mandatory parts covering t already sums above ubCap.
func (p *Profile) buildOverloadReason(t, ubCap int64) []engine.Predicate {
	cover, sumDem := p.collectCoveringSubset(excludeNone, excludeNone, t, ubCap)
	slack := sumDem - ubCap - 1

	buf := p.reasonBuf[:0]
	buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
	buf = p.appendCoveringTasks(buf, cover, t, t+1, slack)
	p.reasonBuf = buf
	return buf
}

// buildPeakReason explains [capacity >= maxHeight] using all mandatory parts
// covering peakTime.
func (p *Profile) buildPeakReason(peakTime int64) []engine.Predicate {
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

// collectCoveringSubsetCached returns a minimal subset of tasks (excluding
// exA and exB) covering profile segment segIdx whose demands exceed threshold,
// caching the full segment cover once per profile version.
func (p *Profile) collectCoveringSubsetCached(exA, exB, segIdx int, segStart, threshold int64) ([]int, int64) {
	if segIdx < 0 || segIdx >= len(p.coverCacheStamp) {
		return p.collectCoveringSubset(exA, exB, segStart, threshold)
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
	return p.takeCoveringPrefix(p.coverCacheData[off:off+p.coverCacheLen[segIdx]], exA, exB, threshold)
}

// collectCoveringSubset gathers a minimal subset of mandatory-part tasks
// (excluding exA and exB) covering time t whose demands strictly exceed
// threshold, preferring root-entailed tasks and larger demands first.
func (p *Profile) collectCoveringSubset(exA, exB int, t, threshold int64) ([]int, int64) {
	p.ensureSCPSynced()
	state := p.state
	startLen := len(p.coverCacheData)
	for _, entry := range p.scp {
		if entry.time > t {
			break
		}
		j := entry.task
		if int(j) == exA || int(j) == exB {
			continue
		}
		st := &state[j]
		if t < int64(st.profEst)+int64(st.dur) {
			p.coverCacheData = append(p.coverCacheData, j)
		}
	}
	all := p.coverCacheData[startLen:]
	p.sortCoveringTasks(all)
	cover, acc := p.takeCoveringPrefix(all, excludeNone, excludeNone, threshold)
	p.coverCacheData = p.coverCacheData[:startLen]
	return cover, acc
}

func (p *Profile) takeCoveringPrefix(candidates []int32, exA, exB int, threshold int64) ([]int, int64) {
	state := p.state
	cover := p.coverBuf[:0]
	var acc int64
	for _, j32 := range candidates {
		j := int(j32)
		if j == exA || j == exB {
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

// sortCoveringTasks orders covering task indices so root-entailed mandatory
// parts come first, then higher demand, then smaller task index. Insertion sort
// is used for len <= 32 to avoid comparator overhead on small covers.
func (p *Profile) sortCoveringTasks(tasks []int32) {
	if len(tasks) <= 1 {
		return
	}
	if len(tasks) > 32 {
		p.sortCoveringTasksLarge(tasks)
		return
	}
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

//go:noinline
func (p *Profile) sortCoveringTasksLarge(tasks []int32) {
	state := p.state
	slices.SortFunc(tasks, func(a, b int32) int {
		aSt := &state[a]
		bSt := &state[b]
		aRoot := aSt.flags&flagProfRoot != 0
		bRoot := bSt.flags&flagProfRoot != 0
		if aRoot != bRoot {
			if aRoot {
				return -1
			}
			return 1
		}
		if c := cmp.Compare(bSt.profDem, aSt.profDem); c != 0 {
			return c
		}
		return cmp.Compare(a, b)
	})
}

func (p *Profile) liftDemandVal(idx int, slack int64) (lifted, relaxed int64) {
	st := &p.state[idx]
	lifted = int64(st.dem)
	if st.flags&flagConstDem != 0 || slack <= 0 {
		return lifted, 0
	}
	initLB := int64(st.initDemLB)
	if lifted <= initLB {
		return lifted, 0
	}
	// Keep lifted demand >= 1 so the task remains strictly contributing.
	maxRelax := min(lifted-initLB, lifted-1)
	relaxed = min(slack, maxRelax)
	return lifted - relaxed, relaxed
}

func (p *Profile) appendLiftedCapacity(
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

func (p *Profile) appendLiftedDemand(
	buf []engine.Predicate,
	idx int,
	slack int64,
) ([]engine.Predicate, int64) {
	st := &p.state[idx]
	if st.flags&flagConstDem != 0 {
		return buf, slack
	}
	lifted, relaxed := p.liftDemandVal(idx, slack)
	if lifted > int64(st.initDemLB) {
		buf = append(buf, varGE64(p.tasks[idx].Demand, lifted))
	}
	return buf, slack - relaxed
}

// appendCoveringTasks appends lifted bounds asserting that each task in cover
// occupies the entire half-open interval [lo, hi) (with [lo, lo+1) pointwise).
func (p *Profile) appendCoveringTasks(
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
