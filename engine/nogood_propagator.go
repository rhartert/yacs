package engine

import "slices"

const (
	coreLBDThreshold         uint32  = 5
	smallInteriorRangeLimit  int64   = 64
	activityRescaleThreshold float64 = 1e100
	activityRescaleFactor    float64 = 1e-100
)

// NogoodPropagator is the priority-0 CP-native nogood propagator implementing
// Pumpkin-style Extended Nogood Propagation with generalized two-variable
// watching and cores/locals database management.
//
// Each nogood is a conjunction p_0 ∧ p_1 ∧ ... ∧ p_{k-1} → ⊥: it is satisfied
// whenever any p_i is false, and conflicts when all p_i are true. Watch lists
// are indexed directly by PredicateID from Assignments.Tracker().
type NogoodPropagator struct {
	nogoods   []*nogood
	permanent []uint32
	cores     []uint32
	locals    []uint32
	watches   [][]nogoodWatch

	activityInc   float64
	activityDecay float64
	numLearned    int
	numCores      int
	removedCount  uint64
	totalCoreLBD  uint64

	// Reusable scratch buffers to keep propagation and DB reduction allocation-free.
	pendingBuf  []PredicateID
	sxBuf       []Predicate
	sotherBuf   []Predicate
	exclBuf     []int32
	reasonBuf   []Predicate
	conflictBuf []Predicate
	lockedSet   ResetSet
}

type nogood struct {
	preds     []Predicate
	activity  float64
	lbd       uint32
	prevPos   uint32
	learned   bool
	core      bool
	protected bool
	deleted   bool
}

type nogoodWatch struct {
	ngID  uint32
	guard Predicate
}

// NewNogoodPropagator creates an empty NogoodPropagator with the given
// nogood activity decay factor (defaults to DefaultOptions.NogoodDecay if out of (0, 1)).
func NewNogoodPropagator(decay float64) *NogoodPropagator {
	if decay <= 0 || decay >= 1 {
		decay = DefaultOptions.NogoodDecay
	}
	return &NogoodPropagator{
		nogoods:       make([]*nogood, 0, 128),
		activityInc:   1.0,
		activityDecay: decay,
		pendingBuf:    make([]PredicateID, 0, 64),
		sxBuf:         make([]Predicate, 0, 16),
		sotherBuf:     make([]Predicate, 0, 32),
		exclBuf:       make([]int32, 0, 16),
		reasonBuf:     make([]Predicate, 0, 32),
		conflictBuf:   make([]Predicate, 0, 32),
	}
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

	ngID := uint32(len(np.nogoods))
	ng := &nogood{preds: clean, prevPos: 2}
	np.nogoods = append(np.nogoods, ng)

	if allSameDomain(clean) {
		conflict, ok := np.propagateSingleVar(a, ngID)
		if !ok {
			ng.deleted = true
			np.conflictBuf = append(np.conflictBuf[:0], conflict...)
			return false
		}
		if a.DecisionLevel() == 0 && hasFalsePredicate(a, clean) {
			ng.deleted = true
			return true
		}
		if !np.finalizeInitialWatches(a, ngID) {
			ng.deleted = true
			return false
		}
		if a.DecisionLevel() == 0 && hasFalsePredicate(a, clean) {
			ng.deleted = true
			return true
		}
	} else {
		placeDistinctVarWatch(clean)
	}

	np.permanent = append(np.permanent, ngID)
	np.addWatch(a, clean[0], ngID, clean[1])
	np.addWatch(a, clean[1], ngID, clean[0])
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

	owned := make([]Predicate, len(preds))
	copy(owned, preds)
	placeLearnedWatches(a, owned)

	ngID := uint32(len(np.nogoods))
	ng := &nogood{
		preds:   owned,
		lbd:     lbd,
		prevPos: 2,
		learned: true,
	}
	np.nogoods = append(np.nogoods, ng)

	if !np.propagateNewLearned(a, ngID) {
		ng.deleted = true
		return ngID, false
	}
	if a.DecisionLevel() == 0 && hasFalsePredicate(a, owned) {
		ng.deleted = true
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
	ng := np.nogoods[ref.NogoodID()]
	skip := int(ref.PropagatedIdx())
	for i, p := range ng.preds {
		if i != skip {
			dst = append(dst, p)
		}
	}
	return dst
}

// ReduceDB promotes low-LBD local nogoods (LBD <= 5) into cores, locks all
// nogoods currently referenced on a's trail, and deletes half of the lowest-
// activity unlocked, unprotected local nogoods with LBD > 2 and length > 2.
func (np *NogoodPropagator) ReduceDB(a *Assignments) {
	// Step 1: Promote qualifying locals to cores and drop dead entries.
	keptLocals := np.locals[:0]
	for _, ngID := range np.locals {
		ng := np.nogoods[ngID]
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
		aNG, bNG := np.nogoods[idA], np.nogoods[idB]
		if aNG.activity < bNG.activity {
			return -1
		}
		if aNG.activity > bNG.activity {
			return 1
		}
		if aNG.lbd > bNG.lbd {
			return -1
		}
		if aNG.lbd < bNG.lbd {
			return 1
		}
		return 0
	})

	// Step 4: Delete up to half of locals, respecting locks and protection.
	target := len(np.locals) / 2
	deleted := 0
	survivors := np.locals[:0]
	for _, ngID := range np.locals {
		ng := np.nogoods[ngID]
		if ng.protected {
			ng.protected = false
			survivors = append(survivors, ngID)
			continue
		}
		canDelete := deleted < target &&
			!np.lockedSet.Contains(int(ngID)) &&
			ng.lbd > 2 &&
			len(ng.preds) > 2
		if canDelete {
			np.deleteNogood(a, ngID)
			deleted++
			continue
		}
		survivors = append(survivors, ngID)
	}
	np.locals = survivors
}

// SimplifyAtRoot removes root-satisfied nogoods and compacts away root-true
// predicates from non-watched positions [2:] at decision level 0.
func (np *NogoodPropagator) SimplifyAtRoot(a *Assignments) {
	if a.DecisionLevel() != 0 {
		return
	}
	np.permanent = np.simplifySliceAtRoot(a, np.permanent)
	np.cores = np.simplifySliceAtRoot(a, np.cores)
	np.locals = np.simplifySliceAtRoot(a, np.locals)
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

// propagateWatchList processes all nogoods watching triggered predicate pid.
func (np *NogoodPropagator) propagateWatchList(a *Assignments, pid PredicateID) ([]Predicate, bool) {
	triggeredPred := a.Tracker().PredicateOf(pid)
	ws := np.watches[pid]
	keep := 0

	for i := 0; i < len(ws); i++ {
		w := ws[i]
		if a.IsFalse(w.guard) {
			ws[keep] = w
			keep++
			continue
		}

		ng := np.nogoods[w.ngID]
		if ng.deleted {
			continue
		}

		preds := ng.preds
		if preds[0] == triggeredPred {
			preds[0], preds[1] = preds[1], preds[0]
		} else if preds[1] != triggeredPred {
			continue
		}

		if a.IsFalse(preds[0]) {
			ws[keep] = nogoodWatch{ngID: w.ngID, guard: preds[0]}
			keep++
			continue
		}

		repl, found, hasOtherOnX := np.findWatchReplacement(a, ng)
		if found {
			preds[1], preds[repl] = preds[repl], preds[1]
			np.addWatch(a, preds[1], w.ngID, preds[0])
			continue
		}

		moved, conflict, ok := np.propagateActiveNogood(a, w.ngID, hasOtherOnX)
		if !ok {
			copy(ws[keep:], ws[i:])
			np.watches[pid] = ws[:keep+len(ws)-i]
			return conflict, false
		}
		if !moved {
			ws[keep] = nogoodWatch{ngID: w.ngID, guard: preds[0]}
			keep++
		}
	}

	np.watches[pid] = ws[:keep]
	return nil, true
}

// findWatchReplacement scans preds[2:] (circularly from ng.prevPos) for a false
// predicate or an unknown predicate on a domain distinct from preds[0].Domain().
// If none is found, hasOtherOnX reports whether any preds[2:] shares preds[0].Domain().
func (np *NogoodPropagator) findWatchReplacement(a *Assignments, ng *nogood) (idx int, found bool, hasOtherOnX bool) {
	preds := ng.preds
	n := len(preds)
	if n <= 2 {
		return 0, false, false
	}

	x := preds[0].Domain()
	start := int(ng.prevPos)
	if start < 2 || start >= n {
		start = 2
	}

	span := n - 2
	for k := 0; k < span; k++ {
		j := start + k
		if j >= n {
			j -= span
		}
		ev := a.Eval(preds[j])
		if ev == TruthFalse {
			ng.prevPos = uint32(j)
			return j, true, false
		}
		if preds[j].Domain() == x {
			hasOtherOnX = true
			continue
		}
		if ev == TruthUnknown {
			ng.prevPos = uint32(j)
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
	ng := np.nogoods[ngID]
	preds := ng.preds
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
		postOK, lifted := a.Post(preds[0].Not(), NogoodReason(ngID, 0))
		if !postOK {
			return false, np.buildUnitConflict(ng, 0, lifted), false
		}
		return false, nil, true
	}

	// Extended Nogood Propagation: multiple predicates target x while all != x are true.
	if conf, propOK := np.propagateSingleVar(a, ngID); !propOK {
		return false, conf, false
	}
	return np.restoreWatchesAfterExtended(a, ngID)
}

// propagateSingleVar performs Extended Nogood Propagation on x = preds[0].Domain()
// assuming every predicate in ng.preds on variables != x is currently true.
func (np *NogoodPropagator) propagateSingleVar(a *Assignments, ngID uint32) ([]Predicate, bool) {
	ng := np.nogoods[ngID]
	preds := ng.preds
	x := preds[0].Domain()

	np.sxBuf = np.sxBuf[:0]
	np.sotherBuf = np.sotherBuf[:0]
	for _, p := range preds {
		if p.Domain() == x {
			np.sxBuf = append(np.sxBuf, p)
		} else {
			np.sotherBuf = append(np.sotherBuf, p)
		}
	}

	initLB := a.InitLowerBound(x)
	initUB := a.InitUpperBound(x)
	minForb := initLB
	maxForb := initUB
	np.exclBuf = np.exclBuf[:0]

	for _, p := range np.sxBuf {
		v := p.Value()
		switch p.Kind() {
		case PredGE:
			if v > minForb {
				minForb = v
			}
		case PredLE:
			if v < maxForb {
				maxForb = v
			}
		case PredEQ:
			if v > minForb {
				minForb = v
			}
			if v < maxForb {
				maxForb = v
			}
		case PredNE:
			np.exclBuf = append(np.exclBuf, v)
		}
	}

	if minForb > maxForb {
		return nil, true
	}

	// Filter exclusions to [minForb, maxForb] (values outside are already implied).
	keptExcl := np.exclBuf[:0]
	for _, d := range np.exclBuf {
		if d >= minForb && d <= maxForb && !containsInt32(keptExcl, d) {
			keptExcl = append(keptExcl, d)
		}
	}
	np.exclBuf = keptExcl

	if len(np.exclBuf) == 0 {
		return np.propagateWithoutExclusions(a, ng, x, minForb, maxForb)
	}
	return np.propagateWithExclusions(a, ng, x, minForb, maxForb)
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
		np.conflictBuf = append(np.conflictBuf[:0], np.sotherBuf...)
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
		ref := np.pushBoundReason(a, np.sotherBuf, x, PredGE, minForb, minForb > initLB)
		if ok, conflict := a.Post(PredLowerBound(x, maxForb+1), ref); !ok {
			return np.recordConflict(ng, conflict), false
		}
		return nil, true
	}

	if maxForb >= ub {
		if minForb > ub {
			return nil, true
		}
		ref := np.pushBoundReason(a, np.sotherBuf, x, PredLE, maxForb, maxForb < initUB)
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

	// Lower-end tightening loop.
	for {
		lb := a.LowerBound(x)
		if lb < minForb || lb > maxForb || containsInt32(np.exclBuf, lb) {
			break
		}
		nextAllowed := maxForb + 1
		dBelow := minForb - 1
		for _, d := range np.exclBuf {
			if d > lb && d < nextAllowed {
				nextAllowed = d
			} else if d < lb && d > dBelow {
				dBelow = d
			}
		}
		ref := np.pushBoundReason(a, np.sotherBuf, x, PredGE, dBelow+1, dBelow+1 > initLB)
		if ok, conflict := a.Post(PredLowerBound(x, nextAllowed), ref); !ok {
			return np.recordConflict(ng, conflict), false
		}
		if a.LowerBound(x) <= lb {
			break
		}
	}

	// Upper-end tightening loop (symmetric mirror).
	for {
		ub := a.UpperBound(x)
		if ub < minForb || ub > maxForb || containsInt32(np.exclBuf, ub) {
			break
		}
		prevAllowed := minForb - 1
		dAbove := maxForb + 1
		for _, d := range np.exclBuf {
			if d < ub && d > prevAllowed {
				prevAllowed = d
			} else if d > ub && d < dAbove {
				dAbove = d
			}
		}
		ref := np.pushBoundReason(a, np.sotherBuf, x, PredLE, dAbove-1, dAbove-1 < initUB)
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
		return np.punchInteriorHoles(a, ng, x, lo, hi, np.exclBuf)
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
			sotherRef = a.Reasons().Push(np.sotherBuf)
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
	ng := np.nogoods[ngID]
	preds := ng.preds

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
		if a.IsUnknown(preds[j]) {
			if u1 == -1 {
				u1 = j
			} else {
				u2 = j
				break
			}
		}
	}

	if a.IsUnknown(preds[0]) {
		if u1 != -1 {
			preds[1], preds[u1] = preds[u1], preds[1]
			np.addWatch(a, preds[1], ngID, preds[0])
			return true, nil, true
		}
		// preds[0] is the sole unknown predicate in the entire nogood.
		postOK, lifted := a.Post(preds[0].Not(), NogoodReason(ngID, 0))
		if !postOK {
			return false, np.buildUnitConflict(ng, 0, lifted), false
		}
		return false, nil, true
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
		postOK, lifted := a.Post(preds[0].Not(), NogoodReason(ngID, 0))
		if !postOK {
			return false, np.buildUnitConflict(ng, 0, lifted), false
		}
		return false, nil, true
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
	ng := np.nogoods[ngID]
	preds := ng.preds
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
		if a.IsUnknown(preds[0]) {
			if ok, lifted := a.Post(preds[0].Not(), NogoodReason(ngID, 0)); !ok {
				np.buildUnitConflict(ng, 0, lifted)
				return false
			}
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
	ng := np.nogoods[ngID]
	preds := ng.preds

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
			if a.IsUnknown(preds[j]) {
				preds[1], preds[j] = preds[j], preds[1]
				break
			}
		}
	}
	if a.IsTrue(preds[0]) {
		for j := 2; j < len(preds); j++ {
			if a.IsUnknown(preds[j]) {
				preds[0], preds[j] = preds[j], preds[0]
				break
			}
		}
	}

	if a.IsUnknown(preds[0]) && a.IsUnknown(preds[1]) {
		return true
	}
	if a.IsUnknown(preds[0]) && a.IsTrue(preds[1]) {
		if ok, lifted := a.Post(preds[0].Not(), NogoodReason(ngID, 0)); !ok {
			np.buildUnitConflict(ng, 0, lifted)
			return false
		}
		return true
	}
	if a.IsTrue(preds[0]) && a.IsUnknown(preds[1]) {
		preds[0], preds[1] = preds[1], preds[0]
		if ok, lifted := a.Post(preds[0].Not(), NogoodReason(ngID, 0)); !ok {
			np.buildUnitConflict(ng, 0, lifted)
			return false
		}
		return true
	}

	np.conflictBuf = append(np.conflictBuf[:0], preds...)
	return false
}

func (np *NogoodPropagator) simplifyNewNogood(a *Assignments, preds []Predicate) ([]Predicate, bool) {
	atRoot := a.DecisionLevel() == 0
	clean := make([]Predicate, 0, len(preds))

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
	return clean, false
}

func (np *NogoodPropagator) simplifySliceAtRoot(a *Assignments, ids []uint32) []uint32 {
	kept := ids[:0]
	for _, ngID := range ids {
		ng := np.nogoods[ngID]
		if ng.deleted {
			continue
		}
		if hasFalsePredicate(a, ng.preds) {
			np.deleteNogood(a, ngID)
			continue
		}
		// Compact away root-true predicates in non-watched positions [2:].
		w := 2
		for i := 2; i < len(ng.preds); i++ {
			if !a.IsTrue(ng.preds[i]) {
				ng.preds[w] = ng.preds[i]
				w++
			}
		}
		ng.preds = ng.preds[:w]
		ng.prevPos = 2
		kept = append(kept, ngID)
	}
	return kept
}

func (np *NogoodPropagator) addWatch(a *Assignments, p Predicate, ngID uint32, guard Predicate) {
	dom := p.Domain()
	pid := a.Tracker().Track(p, a.LowerBound(dom), a.UpperBound(dom))
	if pid == NoPredicateID {
		return
	}
	if int(pid) >= len(np.watches) {
		needed := int(pid) + 1 - len(np.watches)
		np.watches = append(np.watches, make([][]nogoodWatch, needed)...)
	}
	np.watches[pid] = append(np.watches[pid], nogoodWatch{ngID: ngID, guard: guard})
}

func (np *NogoodPropagator) removeWatch(a *Assignments, p Predicate, ngID uint32) {
	pid := a.Tracker().Find(p)
	if pid == NoPredicateID || int(pid) >= len(np.watches) {
		return
	}
	ws := np.watches[pid]
	for i := range ws {
		if ws[i].ngID == ngID {
			ws[i] = ws[len(ws)-1]
			np.watches[pid] = ws[:len(ws)-1]
			return
		}
	}
}

func (np *NogoodPropagator) deleteNogood(a *Assignments, ngID uint32) {
	ng := np.nogoods[ngID]
	if ng.deleted {
		return
	}
	if len(ng.preds) >= 2 {
		np.removeWatch(a, ng.preds[0], ngID)
		np.removeWatch(a, ng.preds[1], ngID)
	}
	ng.deleted = true
	ng.preds = nil
	if ng.learned {
		np.numLearned--
		np.removedCount++
		if ng.core {
			np.numCores--
			np.totalCoreLBD -= uint64(ng.lbd)
		}
	}
}

func (np *NogoodPropagator) bumpNogood(ng *nogood) {
	ng.activity += np.activityInc
	if ng.activity > activityRescaleThreshold {
		np.rescaleActivities()
	}
}

func (np *NogoodPropagator) updateLBD(ngID uint32, newLBD uint32) {
	ng := np.nogoods[ngID]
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
		if ng := np.nogoods[ngID]; !ng.deleted {
			ng.activity *= activityRescaleFactor
		}
	}
	for _, ngID := range np.locals {
		if ng := np.nogoods[ngID]; !ng.deleted {
			ng.activity *= activityRescaleFactor
		}
	}
	np.activityInc *= activityRescaleFactor
}

func (np *NogoodPropagator) pushBoundReason(
	a *Assignments,
	sother []Predicate,
	x DomainID,
	kind PredicateKind,
	boundVal int32,
	includeBound bool,
) ReasonRef {
	np.reasonBuf = append(np.reasonBuf[:0], sother...)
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
	for i, p := range ng.preds {
		if i != propagatedIdx {
			buf = append(buf, p)
		}
	}
	buf = append(buf, lifted...)
	np.conflictBuf = buf
	return buf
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
