package engine

import (
	"cmp"
	"slices"
)

// NogoodPropagator is the priority-0 CP-native nogood propagator implementing
// Extended Nogood Propagation with generalized two-variable watching and
// cores/locals database management.
//
// Each nogood is a conjunction p_0 ∧ p_1 ∧ ... ∧ p_{k-1} → ⊥: it is satisfied
// whenever any p_i is false, and conflicts when all p_i are true. Watch lists
// are indexed directly by PredicateID from Assignments.Tracker().
//
// Generalized two-watch invariant:
//   - Multi-variable nogoods watch preds[0] and preds[1] on two distinct
//     variables whenever at least two non-true variables exist.
//   - Once all predicates on variables != x = preds[0].Domain() are true,
//     Extended Nogood Propagation runs over the single-variable subset S_x.
//   - If S_x leaves a wide interior forbidden range (> 64) unpruned, both
//     watches migrate onto two Unknown predicates of x so the nogood wakes
//     whenever either side of the range becomes active.
type NogoodPropagator struct {
	nogoods   []nogood
	predArena []Predicate
	arenaLive int

	permanent []uint32
	cores     []uint32
	locals    []uint32

	watches []watchList

	activityInc   float64
	activityDecay float64
	numLearned    int
	numCores      int
	removedCount  uint64
	totalCoreLBD  uint64

	// Reusable scratch buffers to keep propagation and DB reduction allocation-free.
	pendingBuf    []PredicateID
	varPredsBuf   []Predicate
	otherPredsBuf []Predicate
	exclValsBuf   []int32
	reasonBuf     []Predicate
	conflictBuf   []Predicate
	cleanBuf      []Predicate
	lockedSet     ResetSet
}

type nogood struct {
	activity    float64
	predOff     uint32
	predLen     uint32
	lbd         uint32
	watchCursor uint32 // circular scan cursor in preds[2:] for watch replacement
	learned     bool
	core        bool
	protected   bool
	deleted     bool
}

// watchList stores blocking guards separately from nogood IDs so the hot scan
// loop packs 8 guards per 64B cache line without {uint32, uint64} struct padding.
type watchList struct {
	guards []Predicate
	ngIDs  []uint32
}

// NewNogoodPropagator creates an empty NogoodPropagator with the given
// nogood activity decay factor (defaults to DefaultOptions.NogoodDecay if out of (0, 1)).
func NewNogoodPropagator(decay float64) *NogoodPropagator {
	if decay <= 0 || decay >= 1 {
		decay = DefaultOptions.NogoodDecay
	}
	return &NogoodPropagator{
		nogoods:       make([]nogood, 0, 128),
		activityInc:   1.0,
		activityDecay: decay,
		pendingBuf:    make([]PredicateID, 0, 64),
		varPredsBuf:   make([]Predicate, 0, 16),
		otherPredsBuf: make([]Predicate, 0, 32),
		exclValsBuf:   make([]int32, 0, 16),
		reasonBuf:     make([]Predicate, 0, 32),
		conflictBuf:   make([]Predicate, 0, 32),
		cleanBuf:      make([]Predicate, 0, 32),
	}
}

func (np *NogoodPropagator) predsOf(ng *nogood) []Predicate {
	return np.predArena[ng.predOff : ng.predOff+ng.predLen]
}

// AddPermanent adds a permanent nogood (preds[0] ∧ ... ∧ preds[k-1] → ⊥).
// At decision level 0, it simplifies against root facts and tautologies: an
// empty simplified nogood returns false (UNSAT); a unit nogood posts p.Not()
// at root; a multi-predicate nogood watches two distinct variables when possible.
func (np *NogoodPropagator) AddPermanent(a *Assignments, preds []Predicate) bool {
	clean, satisfied := np.simplifyNewNogood(a, preds)
	if satisfied {
		return true
	}
	if len(clean) == 0 {
		return false
	}
	if len(clean) == 1 {
		ok, _ := a.Post(clean[0].Not(), NoReason)
		return ok
	}

	off, n := np.allocPreds(clean)
	ngID := uint32(len(np.nogoods))
	np.nogoods = append(np.nogoods, nogood{predOff: off, predLen: n, watchCursor: 2})
	owned := np.predsOf(&np.nogoods[ngID])

	if allSameDomain(owned) {
		conflict, ok := np.propagateSingleVar(a, ngID)
		if !ok {
			np.conflictBuf = append(np.conflictBuf[:0], conflict...)
			np.discardNewNogood(ngID)
			return false
		}
		if !np.finalizeInitialWatches(a, ngID) {
			np.discardNewNogood(ngID)
			return false
		}
		if a.DecisionLevel() == 0 && hasFalsePredicate(a, owned) {
			np.discardNewNogood(ngID)
			return true
		}
	} else {
		placeDistinctVarWatch(owned)
	}

	np.permanent = append(np.permanent, ngID)
	np.addWatch(a, owned[0], ngID, owned[1])
	np.addWatch(a, owned[1], ngID, owned[0])
	return true
}

// AddLearned registers a learned nogood produced by conflict analysis after
// backtracking to backtrackLevel, triggers its immediate asserting/extended
// propagation, and installs watches. Returns (ngID, false) only on immediate
// conflict (accessible via LastConflict).
func (np *NogoodPropagator) AddLearned(a *Assignments, preds []Predicate, lbd uint32) (uint32, bool) {
	if len(preds) == 0 {
		np.conflictBuf = np.conflictBuf[:0]
		return 0, false
	}
	if len(preds) == 1 {
		ok, conflict := a.Post(preds[0].Not(), NoReason)
		if !ok {
			np.conflictBuf = append(np.conflictBuf[:0], conflict...)
			return 0, false
		}
		return 0, true
	}

	off, n := np.allocPreds(preds)
	ngID := uint32(len(np.nogoods))
	np.nogoods = append(np.nogoods, nogood{
		predOff:     off,
		predLen:     n,
		lbd:         lbd,
		watchCursor: 2,
		learned:     true,
	})
	ng := &np.nogoods[ngID]
	owned := np.predsOf(ng)
	placeLearnedWatches(a, owned)

	if !np.propagateNewLearned(a, ngID) {
		np.discardNewNogood(ngID)
		return ngID, false
	}
	if a.DecisionLevel() == 0 && hasFalsePredicate(a, owned) {
		np.discardNewNogood(ngID)
		return ngID, true
	}

	if lbd <= coreLBDThreshold {
		ng.core = true
		np.cores = append(np.cores, ngID)
		np.numCores++
		np.totalCoreLBD += uint64(lbd)
	} else {
		np.locals = append(np.locals, ngID)
	}
	np.numLearned++
	np.bumpNogood(ng)

	np.addWatch(a, owned[0], ngID, owned[1])
	np.addWatch(a, owned[1], ngID, owned[0])
	return ngID, true
}

// Propagate drains all triggered predicates from a.Tracker() and runs unit and
// Extended Nogood Propagation to fixpoint. On conflict, returns (conflict, false)
// where conflict is backed by a reusable buffer valid until the next call.
func (np *NogoodPropagator) Propagate(a *Assignments) ([]Predicate, bool) {
	tracker := a.Tracker()
	for tracker.HasPending() {
		np.pendingBuf = tracker.DrainPending(np.pendingBuf[:0])
		for _, pid := range np.pendingBuf {
			if int(pid) >= len(np.watches) {
				continue
			}
			if conflict, ok := np.propagateWatchList(a, pid); !ok {
				np.pendingBuf = np.pendingBuf[:0]
				return conflict, false
			}
		}
	}
	return nil, true
}

// ResolveReason expands a zero-copy NogoodReason reference by appending every
// predicate of the referenced nogood except the propagated index to dst.
func (np *NogoodPropagator) ResolveReason(ref ReasonRef, dst []Predicate) []Predicate {
	preds := np.predsOf(&np.nogoods[ref.NogoodID()])
	skip := int(ref.PropagatedIdx())
	if skip == 0 && len(preds) > 0 {
		return append(dst, preds[1:]...)
	}
	if uint(skip) >= uint(len(preds)) {
		return append(dst, preds...)
	}
	dst = append(dst, preds[:skip]...)
	return append(dst, preds[skip+1:]...)
}

// ReduceDB promotes low-LBD local nogoods (LBD <= 5) into cores, locks all
// nogoods currently referenced on a's trail, deletes half of the lowest-
// activity unlocked, unprotected local nogoods with LBD > 2 and length > 2,
// and purges deleted watches in a single linear pass.
func (np *NogoodPropagator) ReduceDB(a *Assignments) {
	// Step 1: Promote qualifying locals to cores and drop dead entries.
	keptLocals := np.locals[:0]
	for _, ngID := range np.locals {
		ng := &np.nogoods[ngID]
		if ng.deleted {
			continue
		}
		if ng.lbd <= coreLBDThreshold {
			ng.core = true
			ng.protected = false
			np.cores = append(np.cores, ngID)
			np.numCores++
			np.totalCoreLBD += uint64(ng.lbd)
			continue
		}
		keptLocals = append(keptLocals, ngID)
	}
	np.locals = keptLocals
	if len(np.locals) == 0 {
		np.maybeCompactPredArena()
		return
	}

	// Step 2: Mark all nogoods currently used as reasons on the active trail.
	np.lockedSet.Clear()
	for i := 0; i < a.TrailLen(); i++ {
		ref := a.TrailEntryAt(i).Reason
		if ref.IsNogood() {
			np.lockedSet.Add(int(ref.NogoodID()))
		}
	}

	// Step 3: Sort locals by ascending activity (break ties by higher LBD first).
	slices.SortFunc(np.locals, func(idA, idB uint32) int {
		aNG, bNG := &np.nogoods[idA], &np.nogoods[idB]
		if c := cmp.Compare(aNG.activity, bNG.activity); c != 0 {
			return c
		}
		return cmp.Compare(bNG.lbd, aNG.lbd)
	})

	// Step 4: Mark up to half of locals deleted, respecting locks and protection.
	target := len(np.locals) / 2
	deleted := 0
	survivors := np.locals[:0]
	for _, ngID := range np.locals {
		ng := &np.nogoods[ngID]
		if ng.protected {
			ng.protected = false
			survivors = append(survivors, ngID)
			continue
		}
		canDelete := deleted < target &&
			!np.lockedSet.Contains(int(ngID)) &&
			ng.lbd > 2 &&
			ng.predLen > 2
		if canDelete {
			np.markDeleted(ngID)
			deleted++
			continue
		}
		survivors = append(survivors, ngID)
	}
	np.locals = survivors

	if deleted > 0 {
		np.purgeDeletedWatches()
	}
	np.maybeCompactPredArena()
}

// SimplifyAtRoot removes root-satisfied nogoods, compacts away root-true
// predicates from non-watched positions [2:], and purges deleted watches once
// in a single linear pass at decision level 0.
func (np *NogoodPropagator) SimplifyAtRoot(a *Assignments) {
	if a.DecisionLevel() != 0 {
		return
	}
	var delPerm, delCore, delLocal bool
	np.permanent, delPerm = np.simplifySliceAtRoot(a, np.permanent)
	np.cores, delCore = np.simplifySliceAtRoot(a, np.cores)
	np.locals, delLocal = np.simplifySliceAtRoot(a, np.locals)
	if delPerm || delCore || delLocal {
		np.purgeDeletedWatches()
	}
	np.maybeCompactPredArena()
}

// DecayActivities scales the nogood activity increment by 1/decay.
func (np *NogoodPropagator) DecayActivities() {
	np.activityInc /= np.activityDecay
}

// LastConflict returns the conflict explanation from the most recent failed call.
func (np *NogoodPropagator) LastConflict() []Predicate {
	return np.conflictBuf
}

// NumLearned returns the number of live learned nogoods (cores + locals).
func (np *NogoodPropagator) NumLearned() int {
	return np.numLearned
}

// NumCores returns the number of live core learned nogoods.
func (np *NogoodPropagator) NumCores() int {
	return np.numCores
}

// RemovedCount returns the cumulative count of deleted learned nogoods.
func (np *NogoodPropagator) RemovedCount() uint64 {
	return np.removedCount
}

// TotalCoreLBD returns the sum of LBDs across all live core nogoods.
func (np *NogoodPropagator) TotalCoreLBD() uint64 {
	return np.totalCoreLBD
}

// MeanCoreLBD returns the mean LBD across live core nogoods (0 if none).
func (np *NogoodPropagator) MeanCoreLBD() float64 {
	if np.numCores == 0 {
		return 0
	}
	return float64(np.totalCoreLBD) / float64(np.numCores)
}

const (
	coreLBDThreshold         uint32  = 5
	smallInteriorRangeLimit  int64   = 64
	activityRescaleThreshold float64 = 1e100
	activityRescaleFactor    float64 = 1e-100

	minPredArenaCompact = 8192
)

// propagateWatchList processes all nogoods watching triggered predicate pid.
func (np *NogoodPropagator) propagateWatchList(a *Assignments, pid PredicateID) ([]Predicate, bool) {
	guards := np.watches[pid].guards
	ngIDs := np.watches[pid].ngIDs
	n := len(guards)
	if n == 0 {
		return nil, true
	}
	triggeredPred := a.Tracker().PredicateOf(pid)
	_ = ngIDs[n-1]
	keep := 0

	for i := 0; i < n; i++ {
		guard := guards[i]
		if a.IsFalse(guard) {
			if keep != i {
				guards[keep] = guard
				ngIDs[keep] = ngIDs[i]
			}
			keep++
			continue
		}

		ngID := ngIDs[i]
		ng := &np.nogoods[ngID]
		if ng.deleted {
			continue
		}

		preds := np.predsOf(ng)
		_ = preds[1]
		p0, p1 := preds[0], preds[1]
		switch triggeredPred {
		case p0:
			// Skip swapping preds[0]/preds[1] when the other watch already satisfies the nogood.
			if p1 != guard && a.IsFalse(p1) {
				guards[keep] = p1
				ngIDs[keep] = ngID
				keep++
				continue
			}
			preds[0], preds[1] = p1, p0
		case p1:
			if p0 != guard && a.IsFalse(p0) {
				guards[keep] = p0
				ngIDs[keep] = ngID
				keep++
				continue
			}
		default:
			continue
		}

		repl, found, hasOtherOnX := np.findWatchReplacement(a, ng, preds)
		if found {
			preds[1], preds[repl] = preds[repl], preds[1]
			np.addWatch(a, preds[1], ngID, preds[0])
			continue
		}

		moved, conflict, ok := np.propagateActiveNogood(a, ngID, hasOtherOnX)
		if !ok {
			rem := n - i
			copy(guards[keep:], guards[i:])
			copy(ngIDs[keep:], ngIDs[i:])
			np.watches[pid].guards = guards[:keep+rem]
			np.watches[pid].ngIDs = ngIDs[:keep+rem]
			return conflict, false
		}
		if !moved {
			guards[keep] = np.predsOf(&np.nogoods[ngID])[0]
			ngIDs[keep] = ngID
			keep++
		}
	}

	np.watches[pid].guards = guards[:keep]
	np.watches[pid].ngIDs = ngIDs[:keep]
	return nil, true
}

// findWatchReplacement scans preds[2:] (circularly from ng.watchCursor) for a
// false predicate or an unknown predicate on a domain distinct from
// preds[0].Domain(). If none is found, hasOtherOnX reports whether any
// preds[2:] shares preds[0].Domain().
func (np *NogoodPropagator) findWatchReplacement(a *Assignments, ng *nogood, preds []Predicate) (idx int, found bool, hasOtherOnX bool) {
	n := len(preds)
	if n <= 2 {
		return 0, false, false
	}

	x := preds[0].Domain()
	start := int(ng.watchCursor)
	if start < 2 || start >= n {
		start = 2
	}

	for j := start; j < n; j++ {
		p := preds[j]
		if p.Domain() == x {
			if a.IsFalse(p) {
				ng.watchCursor = uint32(j)
				return j, true, false
			}
			hasOtherOnX = true
			continue
		}
		if !a.IsTrue(p) {
			ng.watchCursor = uint32(j)
			return j, true, false
		}
	}
	for j := 2; j < start; j++ {
		p := preds[j]
		if p.Domain() == x {
			if a.IsFalse(p) {
				ng.watchCursor = uint32(j)
				return j, true, false
			}
			hasOtherOnX = true
			continue
		}
		if !a.IsTrue(p) {
			ng.watchCursor = uint32(j)
			return j, true, false
		}
	}
	return 0, false, hasOtherOnX
}

// propagateActiveNogood runs either fast-path unit propagation (when preds[0]
// is the sole predicate on x) or Extended Nogood Propagation when multiple
// predicates target x, then restores the two-watch invariant.
func (np *NogoodPropagator) propagateActiveNogood(
	a *Assignments,
	ngID uint32,
	hasOtherOnX bool,
) (moved bool, conflict []Predicate, ok bool) {
	ng := &np.nogoods[ngID]
	preds := np.predsOf(ng)
	x := preds[0].Domain()

	// Fast path: preds[0] is the only predicate on x; all preds[1:] are true.
	if !hasOtherOnX && preds[1].Domain() != x {
		if a.IsTrue(preds[0]) {
			if ng.learned {
				np.bumpNogood(ng)
			}
			np.conflictBuf = append(np.conflictBuf[:0], preds...)
			return false, np.conflictBuf, false
		}
		conflict, propOK := np.postUnitNogood(a, ngID)
		return false, conflict, propOK
	}

	// Extended Nogood Propagation: multiple predicates target x while all != x are true.
	if conf, propOK := np.propagateSingleVar(a, ngID); !propOK {
		return false, conf, false
	}
	return np.restoreWatchesAfterExtended(a, ngID)
}

// propagateSingleVar partitions ng's predicates into S_x (predicates on x = preds[0].Domain())
// and S_other (all other variables, assumed currently true), summarizes the
// forbidden domain subset of x, and enforces Extended Nogood Propagation.
func (np *NogoodPropagator) propagateSingleVar(a *Assignments, ngID uint32) ([]Predicate, bool) {
	ng := &np.nogoods[ngID]
	preds := np.predsOf(ng)
	x := preds[0].Domain()

	np.varPredsBuf = np.varPredsBuf[:0]
	np.otherPredsBuf = np.otherPredsBuf[:0]
	for _, p := range preds {
		if p.Domain() == x {
			np.varPredsBuf = append(np.varPredsBuf, p)
		} else {
			np.otherPredsBuf = append(np.otherPredsBuf, p)
		}
	}

	fs, excl := summarizeForbiddenSet(a, x, np.varPredsBuf, np.exclValsBuf)
	np.exclValsBuf = excl
	if fs.minForb > fs.maxForb {
		return nil, true
	}

	if len(np.exclValsBuf) == 0 {
		return np.propagateWithoutExclusions(a, ng, x, fs.minForb, fs.maxForb)
	}
	return np.propagateWithExclusions(a, ng, x, fs.minForb, fs.maxForb)
}

// propagateWithoutExclusions enforces S_other ∧ x ∈ [minForb, maxForb] → ⊥.
func (np *NogoodPropagator) propagateWithoutExclusions(
	a *Assignments,
	ng *nogood,
	x DomainID,
	minForb, maxForb int32,
) ([]Predicate, bool) {
	lb, ub := a.LowerBound(x), a.UpperBound(x)
	initLB, initUB := a.InitLowerBound(x), a.InitUpperBound(x)

	if minForb <= lb && maxForb >= ub {
		if ng.learned {
			np.bumpNogood(ng)
		}
		np.conflictBuf = append(np.conflictBuf[:0], np.otherPredsBuf...)
		if minForb > initLB {
			np.conflictBuf = append(np.conflictBuf, PredLowerBound(x, minForb))
		}
		if maxForb < initUB {
			np.conflictBuf = append(np.conflictBuf, PredUpperBound(x, maxForb))
		}
		return np.conflictBuf, false
	}

	if minForb <= lb {
		if maxForb < lb {
			return nil, true
		}
		ref := np.pushBoundReason(a, np.otherPredsBuf, x, PredGE, minForb, minForb > initLB)
		if ok, conflict := a.Post(PredLowerBound(x, maxForb+1), ref); !ok {
			return np.recordConflict(ng, conflict), false
		}
		return nil, true
	}

	if maxForb >= ub {
		if minForb > ub {
			return nil, true
		}
		ref := np.pushBoundReason(a, np.otherPredsBuf, x, PredLE, maxForb, maxForb < initUB)
		if ok, conflict := a.Post(PredUpperBound(x, minForb-1), ref); !ok {
			return np.recordConflict(ng, conflict), false
		}
		return nil, true
	}

	// Interior forbidden interval (lb < minForb <= maxForb < ub): punch holes if small.
	if int64(maxForb)-int64(minForb) <= smallInteriorRangeLimit {
		return np.punchInteriorHoles(a, ng, x, minForb, maxForb, nil)
	}
	return nil, true
}

// propagateWithExclusions enforces S_other ∧ x ∈ ([minForb, maxForb] \ E) → ⊥
// via iterative lower-end and upper-end bound tightening plus small-range hole removal.
func (np *NogoodPropagator) propagateWithExclusions(
	a *Assignments,
	ng *nogood,
	x DomainID,
	minForb, maxForb int32,
) ([]Predicate, bool) {
	initLB, initUB := a.InitLowerBound(x), a.InitUpperBound(x)

	// Lower-end tightening loop: when lb lies inside a maximal contiguous
	// forbidden run [dBelow+1, nextAllowed-1] bounded by exclusions (or interval
	// endpoints), S_other ∧ [x >= dBelow+1] implies [x >= nextAllowed].
	for {
		lb := a.LowerBound(x)
		if lb < minForb || lb > maxForb || containsInt32(np.exclValsBuf, lb) {
			break
		}
		nextAllowed := maxForb + 1
		dBelow := minForb - 1
		for _, d := range np.exclValsBuf {
			if d > lb && d < nextAllowed {
				nextAllowed = d
			} else if d < lb && d > dBelow {
				dBelow = d
			}
		}
		ref := np.pushBoundReason(a, np.otherPredsBuf, x, PredGE, dBelow+1, dBelow+1 > initLB)
		if ok, conflict := a.Post(PredLowerBound(x, nextAllowed), ref); !ok {
			return np.recordConflict(ng, conflict), false
		}
		if a.LowerBound(x) <= lb {
			break
		}
	}

	// Upper-end tightening loop (symmetric mirror for maximal run [prevAllowed+1, dAbove-1]).
	for {
		ub := a.UpperBound(x)
		if ub < minForb || ub > maxForb || containsInt32(np.exclValsBuf, ub) {
			break
		}
		prevAllowed := minForb - 1
		dAbove := maxForb + 1
		for _, d := range np.exclValsBuf {
			if d < ub && d > prevAllowed {
				prevAllowed = d
			} else if d > ub && d < dAbove {
				dAbove = d
			}
		}
		ref := np.pushBoundReason(a, np.otherPredsBuf, x, PredLE, dAbove-1, dAbove-1 < initUB)
		if ok, conflict := a.Post(PredUpperBound(x, prevAllowed), ref); !ok {
			return np.recordConflict(ng, conflict), false
		}
		if a.UpperBound(x) >= ub {
			break
		}
	}

	// Small interior range: remove remaining forbidden values in [lo, hi] \ E.
	lo := max(minForb, a.LowerBound(x))
	hi := min(maxForb, a.UpperBound(x))
	if lo <= hi && int64(hi)-int64(lo) <= smallInteriorRangeLimit {
		return np.punchInteriorHoles(a, ng, x, lo, hi, np.exclValsBuf)
	}
	return nil, true
}

func (np *NogoodPropagator) punchInteriorHoles(
	a *Assignments,
	ng *nogood,
	x DomainID,
	lo, hi int32,
	excl []int32,
) ([]Predicate, bool) {
	var sotherRef ReasonRef
	pushed := false
	for v := lo; v <= hi; v++ {
		if containsInt32(excl, v) || !a.Contains(x, v) {
			continue
		}
		if !pushed {
			sotherRef = a.Reasons().Push(np.otherPredsBuf)
			pushed = true
		}
		if ok, conflict := a.Post(PredNotEqual(x, v), sotherRef); !ok {
			return np.recordConflict(ng, conflict), false
		}
	}
	return nil, true
}

// restoreWatchesAfterExtended re-establishes the watch invariant after
// Extended Nogood Propagation completes without conflict while iterating
// preds[1]'s watch list.
func (np *NogoodPropagator) restoreWatchesAfterExtended(
	a *Assignments,
	ngID uint32,
) (moved bool, conflict []Predicate, ok bool) {
	ng := &np.nogoods[ngID]
	preds := np.predsOf(ng)

	// If any non-watched predicate became false, move preds[1]'s watch there.
	for j := 2; j < len(preds); j++ {
		if a.IsFalse(preds[j]) {
			preds[1], preds[j] = preds[j], preds[1]
			np.addWatch(a, preds[1], ngID, preds[0])
			return true, nil, true
		}
	}
	if a.IsFalse(preds[0]) {
		return false, nil, true
	}

	// No predicate is false yet (e.g., wide interior forbidden range). Locate
	// unknown predicates in preds[2:] to keep two unknown watches active.
	u1, u2 := -1, -1
	for j := 2; j < len(preds); j++ {
		if !a.IsTrue(preds[j]) {
			if u1 == -1 {
				u1 = j
			} else {
				u2 = j
				break
			}
		}
	}

	if !a.IsTrue(preds[0]) {
		if u1 != -1 {
			preds[1], preds[u1] = preds[u1], preds[1]
			np.addWatch(a, preds[1], ngID, preds[0])
			return true, nil, true
		}
		// preds[0] is the sole unknown predicate in the entire nogood.
		conf, propOK := np.postUnitNogood(a, ngID)
		return false, conf, propOK
	}

	// Both preds[0] and preds[1] are true.
	if u1 != -1 && u2 != -1 {
		oldP0 := preds[0]
		np.removeWatch(a, oldP0, ngID)
		preds[0], preds[u1] = preds[u1], preds[0]
		preds[1], preds[u2] = preds[u2], preds[1]
		np.addWatch(a, preds[0], ngID, preds[1])
		np.addWatch(a, preds[1], ngID, preds[0])
		return true, nil, true
	}
	if u1 != -1 {
		oldP0 := preds[0]
		np.removeWatch(a, oldP0, ngID)
		preds[0], preds[u1] = preds[u1], preds[0]
		np.addWatch(a, preds[0], ngID, preds[1])
		conf, propOK := np.postUnitNogood(a, ngID)
		return false, conf, propOK
	}

	// Zero unknowns and zero false predicates: all predicates are true.
	if ng.learned {
		np.bumpNogood(ng)
	}
	np.conflictBuf = append(np.conflictBuf[:0], preds...)
	return false, np.conflictBuf, false
}

// propagateNewLearned triggers immediate propagation of a newly learned nogood
// before its watches are installed, ensuring preds[0] and preds[1] satisfy the
// two-watch invariant upon return.
func (np *NogoodPropagator) propagateNewLearned(a *Assignments, ngID uint32) bool {
	ng := &np.nogoods[ngID]
	preds := np.predsOf(ng)
	x := preds[0].Domain()

	hasOtherOnX := false
	for j := 1; j < len(preds); j++ {
		if preds[j].Domain() == x {
			hasOtherOnX = true
			break
		}
	}

	if !hasOtherOnX {
		if a.IsTrue(preds[0]) {
			np.conflictBuf = append(np.conflictBuf[:0], preds...)
			return false
		}
		if !a.IsFalse(preds[0]) {
			_, ok := np.postUnitNogood(a, ngID)
			return ok
		}
		return true
	}

	if _, ok := np.propagateSingleVar(a, ngID); !ok {
		return false
	}
	return np.finalizeInitialWatches(a, ngID)
}

// finalizeInitialWatches positions predicates at preds[0] and preds[1] before
// watches are installed for a multi-predicate single-var or CPIP nogood.
func (np *NogoodPropagator) finalizeInitialWatches(a *Assignments, ngID uint32) bool {
	ng := &np.nogoods[ngID]
	preds := np.predsOf(ng)

	if a.IsFalse(preds[0]) || a.IsFalse(preds[1]) {
		return true
	}
	for j := 2; j < len(preds); j++ {
		if a.IsFalse(preds[j]) {
			preds[1], preds[j] = preds[j], preds[1]
			return true
		}
	}

	// Ensure neither watched slot sits on a true predicate if unknowns exist in preds[2:].
	if a.IsTrue(preds[1]) {
		for j := 2; j < len(preds); j++ {
			if !a.IsTrue(preds[j]) {
				preds[1], preds[j] = preds[j], preds[1]
				break
			}
		}
	}
	if a.IsTrue(preds[0]) {
		for j := 2; j < len(preds); j++ {
			if !a.IsTrue(preds[j]) {
				preds[0], preds[j] = preds[j], preds[0]
				break
			}
		}
	}

	p0Unknown := !a.IsTrue(preds[0])
	p1Unknown := !a.IsTrue(preds[1])
	if p0Unknown && p1Unknown {
		return true
	}
	if p0Unknown || p1Unknown {
		if !p0Unknown {
			preds[0], preds[1] = preds[1], preds[0]
		}
		_, ok := np.postUnitNogood(a, ngID)
		return ok
	}

	np.conflictBuf = append(np.conflictBuf[:0], preds...)
	return false
}

func (np *NogoodPropagator) postUnitNogood(a *Assignments, ngID uint32) ([]Predicate, bool) {
	ng := &np.nogoods[ngID]
	if ok, lifted := a.Post(np.predsOf(ng)[0].Not(), NogoodReason(ngID, 0)); !ok {
		return np.buildUnitConflict(ng, 0, lifted), false
	}
	return nil, true
}

func (np *NogoodPropagator) simplifyNewNogood(a *Assignments, preds []Predicate) ([]Predicate, bool) {
	atRoot := a.DecisionLevel() == 0
	clean := np.cleanBuf[:0]

	for _, p := range preds {
		if p == NoPredicate || p.IsTrueConst() {
			continue
		}
		if p.IsFalseConst() {
			return nil, true
		}
		if atRoot {
			switch a.Eval(p) {
			case TruthFalse:
				return nil, true
			case TruthTrue:
				continue
			}
		}
		neg := p.Not()
		dup := false
		for _, existing := range clean {
			if existing == p {
				dup = true
				break
			}
			if existing == neg {
				return nil, true
			}
		}
		if !dup {
			clean = append(clean, p)
		}
	}
	np.cleanBuf = clean
	return clean, false
}

func (np *NogoodPropagator) simplifySliceAtRoot(a *Assignments, ids []uint32) ([]uint32, bool) {
	kept := ids[:0]
	anyDeleted := false
	for _, ngID := range ids {
		ng := &np.nogoods[ngID]
		if ng.deleted {
			continue
		}
		preds := np.predsOf(ng)
		if hasFalsePredicate(a, preds) {
			np.markDeleted(ngID)
			anyDeleted = true
			continue
		}
		// Compact away root-true predicates in non-watched positions [2:].
		oldLen := len(preds)
		w := 2
		for i := 2; i < oldLen; i++ {
			if !a.IsTrue(preds[i]) {
				preds[w] = preds[i]
				w++
			}
		}
		ng.predLen = uint32(w)
		np.arenaLive -= oldLen - w
		ng.watchCursor = 2
		kept = append(kept, ngID)
	}
	return kept, anyDeleted
}

func (np *NogoodPropagator) allocPreds(src []Predicate) (off, n uint32) {
	off = uint32(len(np.predArena))
	np.predArena = append(np.predArena, src...)
	np.arenaLive += len(src)
	return off, uint32(len(src))
}

func (np *NogoodPropagator) discardNewNogood(ngID uint32) {
	ng := &np.nogoods[ngID]
	np.arenaLive -= int(ng.predLen)
	np.predArena = np.predArena[:ng.predOff]
	ng.predLen = 0
	ng.deleted = true
}

func (np *NogoodPropagator) maybeCompactPredArena() {
	if len(np.predArena) >= minPredArenaCompact && np.arenaLive*2 <= len(np.predArena) {
		np.compactPredArena()
	}
}

func (np *NogoodPropagator) compactPredArena() {
	if np.arenaLive == 0 {
		np.predArena = np.predArena[:0]
		return
	}
	// Nogood IDs are assigned in append order, so live spans sit in strictly
	// non-decreasing predOff order and can slide left in-place with zero allocs.
	var pos uint32
	for i := range np.nogoods {
		ng := &np.nogoods[i]
		if ng.deleted || ng.predLen == 0 {
			continue
		}
		if pos != ng.predOff {
			copy(np.predArena[pos:pos+ng.predLen], np.predArena[ng.predOff:ng.predOff+ng.predLen])
			ng.predOff = pos
		}
		pos += ng.predLen
	}
	np.predArena = np.predArena[:pos]
}

func (np *NogoodPropagator) addWatch(a *Assignments, p Predicate, ngID uint32, guard Predicate) {
	dom := p.Domain()
	pid := a.Tracker().Track(p, a.LowerBound(dom), a.UpperBound(dom))
	if pid == NoPredicateID {
		return
	}
	for len(np.watches) <= int(pid) {
		np.watches = append(np.watches, watchList{})
	}
	wl := &np.watches[pid]
	wl.guards = append(wl.guards, guard)
	wl.ngIDs = append(wl.ngIDs, ngID)
}

func (np *NogoodPropagator) removeWatch(a *Assignments, p Predicate, ngID uint32) {
	pid := a.Tracker().Find(p)
	if pid == NoPredicateID || int(pid) >= len(np.watches) {
		return
	}
	wl := &np.watches[pid]
	for i, id := range wl.ngIDs {
		if id == ngID {
			last := len(wl.ngIDs) - 1
			wl.guards[i] = wl.guards[last]
			wl.ngIDs[i] = wl.ngIDs[last]
			wl.guards = wl.guards[:last]
			wl.ngIDs = wl.ngIDs[:last]
			return
		}
	}
}

func (np *NogoodPropagator) markDeleted(ngID uint32) {
	ng := &np.nogoods[ngID]
	if ng.deleted {
		return
	}
	np.arenaLive -= int(ng.predLen)
	ng.deleted = true
	ng.predLen = 0
	if ng.learned {
		np.numLearned--
		np.removedCount++
		if ng.core {
			np.numCores--
			np.totalCoreLBD -= uint64(ng.lbd)
		}
	}
}

// purgeDeletedWatches compacts all watch lists in a single linear pass,
// avoiding O(deleted * avgWatchLen) per-nogood removals during ReduceDB/Simplify.
func (np *NogoodPropagator) purgeDeletedWatches() {
	for pid := range np.watches {
		wl := &np.watches[pid]
		guards := wl.guards
		ngIDs := wl.ngIDs
		if len(ngIDs) == 0 {
			continue
		}
		keep := 0
		for i, ngID := range ngIDs {
			if !np.nogoods[ngID].deleted {
				if keep != i {
					guards[keep] = guards[i]
					ngIDs[keep] = ngID
				}
				keep++
			}
		}
		wl.guards = guards[:keep]
		wl.ngIDs = ngIDs[:keep]
	}
}

func (np *NogoodPropagator) bumpNogood(ng *nogood) {
	ng.activity += np.activityInc
	if ng.activity > activityRescaleThreshold {
		np.rescaleActivities()
	}
}

func (np *NogoodPropagator) updateLBD(ngID uint32, newLBD uint32) {
	ng := &np.nogoods[ngID]
	if ng.deleted || !ng.learned || newLBD >= ng.lbd {
		return
	}
	oldLBD := ng.lbd
	ng.lbd = newLBD
	if ng.core {
		np.totalCoreLBD -= uint64(oldLBD - newLBD)
		return
	}
	ng.protected = true
}

func (np *NogoodPropagator) rescaleActivities() {
	for _, ngID := range np.cores {
		if ng := &np.nogoods[ngID]; !ng.deleted {
			ng.activity *= activityRescaleFactor
		}
	}
	for _, ngID := range np.locals {
		if ng := &np.nogoods[ngID]; !ng.deleted {
			ng.activity *= activityRescaleFactor
		}
	}
	np.activityInc *= activityRescaleFactor
}

func (np *NogoodPropagator) pushBoundReason(
	a *Assignments,
	otherPreds []Predicate,
	x DomainID,
	kind PredicateKind,
	boundVal int32,
	includeBound bool,
) ReasonRef {
	np.reasonBuf = append(np.reasonBuf[:0], otherPreds...)
	if includeBound {
		np.reasonBuf = append(np.reasonBuf, NewPredicate(x, kind, boundVal))
	}
	return a.Reasons().Push(np.reasonBuf)
}

func (np *NogoodPropagator) recordConflict(ng *nogood, conflict []Predicate) []Predicate {
	if ng.learned {
		np.bumpNogood(ng)
	}
	np.conflictBuf = append(np.conflictBuf[:0], conflict...)
	return np.conflictBuf
}

func (np *NogoodPropagator) buildUnitConflict(ng *nogood, propagatedIdx int, lifted []Predicate) []Predicate {
	if ng.learned {
		np.bumpNogood(ng)
	}
	buf := np.conflictBuf[:0]
	for i, p := range np.predsOf(ng) {
		if i != propagatedIdx {
			buf = append(buf, p)
		}
	}
	buf = append(buf, lifted...)
	np.conflictBuf = buf
	return buf
}

// forbiddenSet represents the forbidden domain interval [minForb, maxForb] of a
// single variable (with exclusions stored separately), shared by Extended Nogood
// Propagation and CPIP asserting checks.
type forbiddenSet struct {
	minForb int32
	maxForb int32
	hasLB   bool
	hasUB   bool
}

// summarizeForbiddenSet parses a single-variable predicate slice into its
// tightened forbidden interval [minForb, maxForb] clamped to initial domain
// bounds and returns deduplicated PredNE exclusions lying inside [minForb, maxForb].
func summarizeForbiddenSet(a *Assignments, x DomainID, preds []Predicate, exclDst []int32) (forbiddenSet, []int32) {
	fs := forbiddenSet{
		minForb: a.InitLowerBound(x),
		maxForb: a.InitUpperBound(x),
	}
	excl := exclDst[:0]

	for _, p := range preds {
		v := p.Value()
		switch p.Kind() {
		case PredGE:
			if v > fs.minForb {
				fs.minForb = v
				fs.hasLB = true
			}
		case PredLE:
			if v < fs.maxForb {
				fs.maxForb = v
				fs.hasUB = true
			}
		case PredEQ:
			if v > fs.minForb {
				fs.minForb = v
				fs.hasLB = true
			}
			if v < fs.maxForb {
				fs.maxForb = v
				fs.hasUB = true
			}
		case PredNE:
			excl = append(excl, v)
		}
	}

	kept := excl[:0]
	for _, d := range excl {
		if d >= fs.minForb && d <= fs.maxForb && !containsInt32(kept, d) {
			kept = append(kept, d)
		}
	}
	return fs, kept
}

func placeDistinctVarWatch(preds []Predicate) {
	if len(preds) < 2 || preds[1].Domain() != preds[0].Domain() {
		return
	}
	x := preds[0].Domain()
	for j := 2; j < len(preds); j++ {
		if preds[j].Domain() != x {
			preds[1], preds[j] = preds[j], preds[1]
			return
		}
	}
}

func placeLearnedWatches(a *Assignments, preds []Predicate) {
	if len(preds) < 2 {
		return
	}
	x := preds[0].Domain()
	bestIdx := -1
	var bestDL int32 = -1
	bestDiffVar := false

	for j := 1; j < len(preds); j++ {
		dl, _, ok := a.UpdateInfo(preds[j])
		if !ok {
			continue
		}
		diffVar := preds[j].Domain() != x
		if dl > bestDL || (dl == bestDL && diffVar && !bestDiffVar) {
			bestDL = dl
			bestIdx = j
			bestDiffVar = diffVar
		}
	}
	if bestIdx > 1 {
		preds[1], preds[bestIdx] = preds[bestIdx], preds[1]
	}
}

func allSameDomain(preds []Predicate) bool {
	if len(preds) <= 1 {
		return true
	}
	x := preds[0].Domain()
	for _, p := range preds[1:] {
		if p.Domain() != x {
			return false
		}
	}
	return true
}

func hasFalsePredicate(a *Assignments, preds []Predicate) bool {
	for _, p := range preds {
		if a.IsFalse(p) {
			return true
		}
	}
	return false
}

func containsInt32(s []int32, val int32) bool {
	for _, v := range s {
		if v == val {
			return true
		}
	}
	return false
}
