package engine

import "math"

// DomainEvent is a bitmask of domain modifications emitted to a DomainObserver.
// EventRemoval is emitted for interior hole removals; EventLowerBound and
// EventUpperBound are emitted for bound tightenings, with EventAssign set
// whenever lb becomes equal to ub.
type DomainEvent uint8

const (
	EventLowerBound DomainEvent = 1 << iota
	EventUpperBound
	EventRemoval
	EventAssign

	EventBounds = EventLowerBound | EventUpperBound
	EventAny    = EventLowerBound | EventUpperBound | EventRemoval | EventAssign
)

// DomainObserver receives domain-change events from Assignments without
// coupling domain state to Solver's propagation queue.
type DomainObserver interface {
	OnDomainEvent(id DomainID, ev DomainEvent)
}

// TrailEntry records a single atomic domain tightening on Assignments's trail.
// An interior equality assignment (where both lb and ub tighten simultaneously)
// is stored as a single PredEQ entry; single-bound tightenings and holes are
// stored as PredGE, PredLE, or PredNE.
type TrailEntry struct {
	Pred       Predicate
	Reason     ReasonRef
	Level      int32
	IsDecision bool
}

// Assignments maintains integer variable domains, chronological update stacks,
// hole maps, the propagation trail, and synchronized reversible state (Trail,
// ReasonStore, PredicateTracker).
//
// Core invariants:
//   - For every variable x, bounds[x].lb <= bounds[x].ub and neither lb nor ub
//     is ever in holes[x] (enforced via explicit hole-skipping trail entries).
//   - lbUpdates[x] has strictly increasing values; ubUpdates[x] has strictly
//     decreasing values; both are ordered by non-decreasing decision level and
//     strictly increasing trailPos for O(log n) UpdateInfo binary search.
type Assignments struct {
	bounds     []boundPair
	initBounds []boundPair
	lbUpdates  [][]boundUpdate
	ubUpdates  [][]boundUpdate
	holes      []map[int32]holeStamp

	trail         []TrailEntry
	trailLevels   []int // trailLevels[k] is len(trail) at end of level k (start of level k+1)
	decisionLevel int

	revTrail *Trail
	reasons  *ReasonStore
	tracker  *PredicateTracker
	observer DomainObserver

	conflictBuf []Predicate
	reasonBuf   []Predicate
}

type boundPair struct {
	lb int32
	ub int32
}

type boundUpdate struct {
	val      int32
	level    int32
	trailPos int32
}

// holeStamp packs (level int32, trailPos+1 int32) into a single non-zero uint64
// so a single-value map lookup a.holes[dom][v] != 0 tests hole membership in O(1).
type holeStamp uint64

func makeHoleStamp(level, trailPos int32) holeStamp {
	return holeStamp((uint64(uint32(level)) << 32) | uint64(uint32(trailPos)+1))
}

func (s holeStamp) level() int32 {
	return int32(s >> 32)
}

func (s holeStamp) trailPos() int32 {
	return int32(uint32(s)) - 1
}

// NewAssignments initializes an empty Assignments store with synchronized
// Trail, ReasonStore, and PredicateTracker.
func NewAssignments() *Assignments {
	revTrail := NewTrail()
	return &Assignments{
		revTrail:    revTrail,
		reasons:     NewReasonStore(),
		tracker:     NewPredicateTracker(revTrail),
		trail:       make([]TrailEntry, 0, 128),
		conflictBuf: make([]Predicate, 0, 16),
		reasonBuf:   make([]Predicate, 0, 16),
	}
}

// SetObserver installs (or clears if nil) the callback notified on domain changes.
func (a *Assignments) SetObserver(obs DomainObserver) {
	a.observer = obs
}

// Trail returns the reversible Trail synchronized with Assignments's decision levels.
func (a *Assignments) Trail() *Trail {
	return a.revTrail
}

// Reasons returns the ReasonStore synchronized with Assignments's decision levels.
func (a *Assignments) Reasons() *ReasonStore {
	return a.reasons
}

// Tracker returns the PredicateTracker synchronized with Assignments's updates.
func (a *Assignments) Tracker() *PredicateTracker {
	return a.tracker
}

// NewDomain creates a new integer domain [lb, ub] and returns its DomainID.
// Panics if lb > ub or if either bound collides with the int32 sentinels
// (math.MinInt32 / math.MaxInt32).
func (a *Assignments) NewDomain(lb, ub int32) DomainID {
	if lb > ub {
		panic("engine: NewDomain requires lb <= ub")
	}
	if lb == math.MinInt32 || ub == math.MaxInt32 {
		panic("engine: NewDomain bounds must lie strictly inside (MinInt32, MaxInt32)")
	}
	id := DomainID(len(a.bounds))
	pair := boundPair{lb: lb, ub: ub}
	a.bounds = append(a.bounds, pair)
	a.initBounds = append(a.initBounds, pair)
	a.lbUpdates = append(a.lbUpdates, nil)
	a.ubUpdates = append(a.ubUpdates, nil)
	a.holes = append(a.holes, nil)
	a.tracker.AddVariable()
	return id
}

// NumDomains returns the total number of registered integer domains.
func (a *Assignments) NumDomains() int {
	return len(a.bounds)
}

// DecisionLevel returns the current search decision level (0 at root).
func (a *Assignments) DecisionLevel() int {
	return a.decisionLevel
}

// TrailLen returns the number of entries currently on the propagation trail.
func (a *Assignments) TrailLen() int {
	return len(a.trail)
}

// TrailEntryAt returns the trail entry at chronological position pos.
func (a *Assignments) TrailEntryAt(pos int) TrailEntry {
	return a.trail[pos]
}

// DecisionTrailPos returns the starting trail position of the current decision
// level, or -1 at decision level 0.
func (a *Assignments) DecisionTrailPos() int {
	if a.decisionLevel == 0 {
		return -1
	}
	return a.trailLevels[a.decisionLevel-1]
}

// DecisionTrailPosAt returns the starting trail position of the given decision
// level (1..DecisionLevel()), or -1 if out of range.
func (a *Assignments) DecisionTrailPosAt(level int) int {
	if level <= 0 || level > a.decisionLevel {
		return -1
	}
	return a.trailLevels[level-1]
}

// NewDecisionLevel opens a new decision level across Assignments, Trail, and ReasonStore.
func (a *Assignments) NewDecisionLevel() {
	a.trailLevels = append(a.trailLevels, len(a.trail))
	a.decisionLevel++
	a.revTrail.NewLevel()
	a.reasons.NewLevel()
}

// BacktrackTo restores all domains, update histories, holes, reversible trail
// slots, and eager reasons to their state at the given decision level.
func (a *Assignments) BacktrackTo(level int) {
	if level < 0 {
		level = 0
	}
	if level >= a.decisionLevel {
		return
	}

	target := a.trailLevels[level]
	trail := a.trail
	bounds := a.bounds
	initBounds := a.initBounds
	lbUpdates := a.lbUpdates
	ubUpdates := a.ubUpdates
	holes := a.holes
	for i := len(trail) - 1; i >= target; i-- {
		p := trail[i].Pred
		dom := p.Domain()
		switch p.Kind() {
		case PredGE:
			ups := lbUpdates[dom]
			n := len(ups) - 1
			ups = ups[:n]
			lbUpdates[dom] = ups
			if n > 0 {
				bounds[dom].lb = ups[n-1].val
			} else {
				bounds[dom].lb = initBounds[dom].lb
			}
		case PredLE:
			ups := ubUpdates[dom]
			n := len(ups) - 1
			ups = ups[:n]
			ubUpdates[dom] = ups
			if n > 0 {
				bounds[dom].ub = ups[n-1].val
			} else {
				bounds[dom].ub = initBounds[dom].ub
			}
		case PredEQ:
			var b boundPair
			lbUps := lbUpdates[dom]
			nLB := len(lbUps) - 1
			lbUps = lbUps[:nLB]
			lbUpdates[dom] = lbUps
			if nLB > 0 {
				b.lb = lbUps[nLB-1].val
			} else {
				b.lb = initBounds[dom].lb
			}
			ubUps := ubUpdates[dom]
			nUB := len(ubUps) - 1
			ubUps = ubUps[:nUB]
			ubUpdates[dom] = ubUps
			if nUB > 0 {
				b.ub = ubUps[nUB-1].val
			} else {
				b.ub = initBounds[dom].ub
			}
			bounds[dom] = b
		case PredNE:
			delete(holes[dom], p.Value())
		}
	}

	a.trail = trail[:target]
	a.trailLevels = a.trailLevels[:level]
	a.decisionLevel = level
	a.revTrail.BacktrackTo(level)
	a.reasons.BacktrackTo(level)
	a.tracker.ClearPending()
}

// Post enforces predicate p with explanation reason.
//
// Returns (true, nil) if p is already entailed or applied without conflict.
// On conflict, returns (false, conflict) where conflict is backed by a reusable
// buffer valid until the next Post call. If reason is an eager ReasonStore slice,
// its predicates are included alongside the lifted falsifying predicate(s); if
// reason is NoReason or a NogoodReason, only the lifted falsifying predicate(s)
// are returned (callers expand nogood reasons directly).
func (a *Assignments) Post(p Predicate, reason ReasonRef) (bool, []Predicate) {
	return a.post(p, reason, false)
}

// PostDecision enforces branching decision p with NoReason and IsDecision=true.
func (a *Assignments) PostDecision(p Predicate) (bool, []Predicate) {
	return a.post(p, NoReason, true)
}

// LowerBound returns the current lower bound of domain id.
func (a *Assignments) LowerBound(id DomainID) int32 {
	return a.bounds[id].lb
}

// UpperBound returns the current upper bound of domain id.
func (a *Assignments) UpperBound(id DomainID) int32 {
	return a.bounds[id].ub
}

// InitLowerBound returns the initial lower bound of domain id.
func (a *Assignments) InitLowerBound(id DomainID) int32 {
	return a.initBounds[id].lb
}

// InitUpperBound returns the initial upper bound of domain id.
func (a *Assignments) InitUpperBound(id DomainID) int32 {
	return a.initBounds[id].ub
}

// Contains reports whether val is currently in domain id.
func (a *Assignments) Contains(id DomainID, val int32) bool {
	b := a.bounds[id]
	if val < b.lb || val > b.ub {
		return false
	}
	return !a.hasHole(id, val)
}

// IsAssigned reports whether domain id is fixed to a single value.
func (a *Assignments) IsAssigned(id DomainID) bool {
	b := a.bounds[id]
	return b.lb == b.ub
}

// Value returns the assigned value of domain id (valid when IsAssigned(id)).
func (a *Assignments) Value(id DomainID) int32 {
	return a.bounds[id].lb
}

// DomainSizeEstimate returns an O(1) upper bound on domain id's cardinality
// (ub - lb + 1), which equals 1 if and only if the domain is assigned.
func (a *Assignments) DomainSizeEstimate(id DomainID) int64 {
	b := a.bounds[id]
	return int64(b.ub) - int64(b.lb) + 1
}

// VarLowerBound returns the current lower bound of affine view v.
func (a *Assignments) VarLowerBound(v IntVar) int32 {
	if v.ID == NoDomain || v.Scale == 0 {
		return v.Offset
	}
	if v.Scale == 1 {
		return a.bounds[v.ID].lb + v.Offset
	}
	return affineLowerBound(v, a.bounds[v.ID])
}

// VarUpperBound returns the current upper bound of affine view v.
func (a *Assignments) VarUpperBound(v IntVar) int32 {
	if v.ID == NoDomain || v.Scale == 0 {
		return v.Offset
	}
	if v.Scale == 1 {
		return a.bounds[v.ID].ub + v.Offset
	}
	return affineUpperBound(v, a.bounds[v.ID])
}

// VarInitLowerBound returns the initial lower bound of affine view v.
func (a *Assignments) VarInitLowerBound(v IntVar) int32 {
	if v.ID == NoDomain || v.Scale == 0 {
		return v.Offset
	}
	if v.Scale == 1 {
		return a.initBounds[v.ID].lb + v.Offset
	}
	return affineLowerBound(v, a.initBounds[v.ID])
}

// VarInitUpperBound returns the initial upper bound of affine view v.
func (a *Assignments) VarInitUpperBound(v IntVar) int32 {
	if v.ID == NoDomain || v.Scale == 0 {
		return v.Offset
	}
	if v.Scale == 1 {
		return a.initBounds[v.ID].ub + v.Offset
	}
	return affineUpperBound(v, a.initBounds[v.ID])
}

// VarContains reports whether val is currently in the domain of affine view v.
func (a *Assignments) VarContains(v IntVar, val int32) bool {
	if v.IsConst() {
		return val == v.Offset
	}
	diff := int64(val) - int64(v.Offset)
	var q int64
	switch v.Scale {
	case 1:
		q = diff
	case -1:
		q = -diff
	default:
		scale := int64(v.Scale)
		if diff%scale != 0 {
			return false
		}
		q = diff / scale
	}
	if q < math.MinInt32 || q > math.MaxInt32 {
		return false
	}
	return a.Contains(v.ID, int32(q))
}

// VarIsAssigned reports whether affine view v is fixed to a single value.
func (a *Assignments) VarIsAssigned(v IntVar) bool {
	if v.IsConst() {
		return true
	}
	return a.IsAssigned(v.ID)
}

// VarValue returns the assigned value of affine view v (valid when VarIsAssigned(v)).
func (a *Assignments) VarValue(v IntVar) int32 {
	if v.ID == NoDomain || v.Scale == 0 {
		return v.Offset
	}
	if v.Scale == 1 {
		return a.bounds[v.ID].lb + v.Offset
	}
	return int32(int64(v.Scale)*int64(a.bounds[v.ID].lb) + int64(v.Offset))
}

// VarDomainSizeEstimate returns an O(1) upper bound on the domain cardinality of v.
func (a *Assignments) VarDomainSizeEstimate(v IntVar) int64 {
	if v.IsConst() {
		return 1
	}
	return a.DomainSizeEstimate(v.ID)
}

// Eval evaluates predicate p under the current domain state.
func (a *Assignments) Eval(p Predicate) TruthValue {
	if p >= FalsePredicate {
		if p == TruePredicate {
			return TruthTrue
		}
		if p == FalsePredicate {
			return TruthFalse
		}
		return TruthUnknown
	}

	dom := DomainID(p >> domainShift)
	b := a.bounds[dom]
	v := int32(p)
	switch p & (kindMask << kindShift) {
	case Predicate(PredGE) << kindShift:
		if b.lb >= v {
			return TruthTrue
		}
		if b.ub < v {
			return TruthFalse
		}
		return TruthUnknown
	case Predicate(PredLE) << kindShift:
		if b.ub <= v {
			return TruthTrue
		}
		if b.lb > v {
			return TruthFalse
		}
		return TruthUnknown
	default:
		return a.evalEqNe(dom, p.Kind(), b, v)
	}
}

func (a *Assignments) evalEqNe(dom DomainID, kind PredicateKind, b boundPair, v int32) TruthValue {
	if kind == PredEQ {
		if b.lb == v && b.ub == v {
			return TruthTrue
		}
		if v < b.lb || v > b.ub || a.hasHole(dom, v) {
			return TruthFalse
		}
		return TruthUnknown
	}
	// PredNE
	if v < b.lb || v > b.ub {
		return TruthTrue
	}
	if b.lb == v && b.ub == v {
		return TruthFalse
	}
	if a.hasHole(dom, v) {
		return TruthTrue
	}
	return TruthUnknown
}

// IsTrue reports whether p is currently entailed.
// Kept within Go's inline budget so hot nogood watch checks avoid call overhead:
// p >= FalsePredicate matches all sentinel predicates (False < True < No), and
// a.holes[dom][v] != 0 safely returns false for nil hole maps.
func (a *Assignments) IsTrue(p Predicate) bool {
	if p >= FalsePredicate {
		return p == TruePredicate
	}
	b := a.bounds[p>>domainShift]
	v := int32(p)
	switch p & (kindMask << kindShift) {
	case Predicate(PredGE) << kindShift:
		return b.lb >= v
	case Predicate(PredLE) << kindShift:
		return b.ub <= v
	case Predicate(PredEQ) << kindShift:
		return b == boundPair{lb: v, ub: v}
	}
	return v < b.lb || v > b.ub || a.holes[p>>domainShift][v] != 0
}

// IsFalse reports whether p is currently falsified.
// Kept within Go's inline budget so hot nogood watch checks avoid call overhead.
func (a *Assignments) IsFalse(p Predicate) bool {
	if p >= FalsePredicate {
		return p == FalsePredicate
	}
	b := a.bounds[p>>domainShift]
	v := int32(p)
	switch p & (kindMask << kindShift) {
	case Predicate(PredGE) << kindShift:
		return b.ub < v
	case Predicate(PredLE) << kindShift:
		return b.lb > v
	case Predicate(PredNE) << kindShift:
		return b == boundPair{lb: v, ub: v}
	}
	return v < b.lb || v > b.ub || a.holes[p>>domainShift][v] != 0
}

// IsUnknown reports whether p is neither entailed nor falsified.
func (a *Assignments) IsUnknown(p Predicate) bool {
	return a.Eval(p) == TruthUnknown
}

// UpdateInfo returns the earliest (decisionLevel, trailPos) at which currently
// true predicate p became entailed, resolving implicitly-entailed (lifted)
// predicates via hybrid binary search + short linear scan. Returns (0, -1, true)
// for predicates entailed at initial domain setup, and (0, 0, false) if p is
// not currently true.
func (a *Assignments) UpdateInfo(p Predicate) (dl, trailPos int32, ok bool) {
	if p >= FalsePredicate {
		if p == TruePredicate {
			return 0, -1, true
		}
		return 0, 0, false
	}

	dom := DomainID(p >> domainShift)
	v := int32(p)
	switch p & (kindMask << kindShift) {
	case Predicate(PredGE) << kindShift:
		if v <= a.initBounds[dom].lb {
			return 0, -1, true
		}
		updates := a.lbUpdates[dom]
		n := len(updates)
		// Checking updates[n-1].val avoids loading bounds[dom].lb; checking
		// updates[n-2] before updates[0] hits the hot top-of-stack cache line.
		if n == 0 || updates[n-1].val < v {
			return 0, 0, false
		}
		if n == 1 {
			u := updates[0]
			return u.level, u.trailPos, true
		}
		if updates[n-2].val < v {
			u := updates[n-1]
			return u.level, u.trailPos, true
		}
		if updates[0].val >= v {
			u := updates[0]
			return u.level, u.trailPos, true
		}
		cur := updates[1 : n-1]
		lo, hi := 0, len(cur)-1
		for hi-lo > 8 {
			mid := int(uint(lo+hi) >> 1)
			if cur[mid].val >= v {
				hi = mid
			} else {
				lo = mid + 1
			}
		}
		for lo < hi && cur[lo].val < v {
			lo++
		}
		u := cur[lo]
		return u.level, u.trailPos, true
	case Predicate(PredLE) << kindShift:
		if v >= a.initBounds[dom].ub {
			return 0, -1, true
		}
		updates := a.ubUpdates[dom]
		n := len(updates)
		if n == 0 || updates[n-1].val > v {
			return 0, 0, false
		}
		if n == 1 {
			u := updates[0]
			return u.level, u.trailPos, true
		}
		if updates[n-2].val > v {
			u := updates[n-1]
			return u.level, u.trailPos, true
		}
		if updates[0].val <= v {
			u := updates[0]
			return u.level, u.trailPos, true
		}
		cur := updates[1 : n-1]
		lo, hi := 0, len(cur)-1
		for hi-lo > 8 {
			mid := int(uint(lo+hi) >> 1)
			if cur[mid].val <= v {
				hi = mid
			} else {
				lo = mid + 1
			}
		}
		for lo < hi && cur[lo].val > v {
			lo++
		}
		u := cur[lo]
		return u.level, u.trailPos, true
	default:
		return a.updateInfoEqNe(dom, p.Kind(), v)
	}
}

func (a *Assignments) updateInfoEqNe(dom DomainID, kind PredicateKind, v int32) (dl, trailPos int32, ok bool) {
	if kind == PredEQ {
		b := a.bounds[dom]
		if b.lb != v || b.ub != v {
			return 0, 0, false
		}
		dlLB, posLB, _ := a.UpdateInfo(PredLowerBound(dom, v))
		dlUB, posUB, _ := a.UpdateInfo(PredUpperBound(dom, v))
		if posLB >= posUB {
			return dlLB, posLB, true
		}
		return dlUB, posUB, true
	}
	// PredNE
	initB := a.initBounds[dom]
	if v < initB.lb || v > initB.ub {
		return 0, -1, true
	}
	// Check explicit holes before current bounds: a hole skipped by a later
	// bound update appears in that bound's reason, so returning the bound's
	// trailPos would create a cycle in the implication graph.
	if m := a.holes[dom]; len(m) > 0 {
		if stamp, found := m[v]; found {
			return stamp.level(), stamp.trailPos(), true
		}
	}
	b := a.bounds[dom]
	if v < b.lb {
		return a.UpdateInfo(PredLowerBound(dom, v+1))
	}
	if v > b.ub {
		return a.UpdateInfo(PredUpperBound(dom, v-1))
	}
	return 0, 0, false
}

// LowerBoundAtLevel returns the lower bound of id as of the end of decision
// level dl via binary search (used by CPIP asserting checks before backtracking).
func (a *Assignments) LowerBoundAtLevel(id DomainID, dl int32) int32 {
	return boundAtLevel(a.lbUpdates[id], a.initBounds[id].lb, dl)
}

// UpperBoundAtLevel returns the upper bound of id as of the end of decision
// level dl via binary search (used by CPIP asserting checks before backtracking).
func (a *Assignments) UpperBoundAtLevel(id DomainID, dl int32) int32 {
	return boundAtLevel(a.ubUpdates[id], a.initBounds[id].ub, dl)
}

// ContainsAtLevel reports whether val belonged to domain id as of the end of
// decision level dl.
func (a *Assignments) ContainsAtLevel(id DomainID, val, dl int32) bool {
	if val < a.LowerBoundAtLevel(id, dl) || val > a.UpperBoundAtLevel(id, dl) {
		return false
	}
	if m := a.holes[id]; len(m) > 0 {
		if stamp, found := m[val]; found && stamp.level() <= dl {
			return false
		}
	}
	return true
}

func (a *Assignments) post(p Predicate, reason ReasonRef, isDecision bool) (bool, []Predicate) {
	dom := p.Domain()
	if dom.isSentinel() {
		if dom == trueDomain {
			return true, nil
		}
		return false, a.buildConflict(reason)
	}

	v := p.Value()
	switch p.Kind() {
	case PredGE:
		return a.postLowerBound(dom, v, reason, isDecision)
	case PredLE:
		return a.postUpperBound(dom, v, reason, isDecision)
	case PredEQ:
		return a.postEqual(dom, v, reason, isDecision)
	default:
		return a.postNotEqual(dom, v, reason, isDecision)
	}
}

func (a *Assignments) postLowerBound(x DomainID, v int32, reason ReasonRef, isDecision bool) (bool, []Predicate) {
	b := a.bounds[x]
	if v <= b.lb {
		return true, nil
	}
	if v > b.ub {
		return false, a.buildConflict(reason, PredUpperBound(x, v-1))
	}

	oldLB := b.lb
	a.pushLowerBoundEntry(x, v, reason, isDecision)

	finalLB := v
	if a.hasHole(x, v) {
		finalLB = a.skipLowerHoles(x, v)
	}

	a.tracker.OnLowerBound(x, oldLB, finalLB, b.ub)
	a.notifyObserver(x, EventLowerBound, finalLB == b.ub)
	return true, nil
}

func (a *Assignments) postUpperBound(x DomainID, v int32, reason ReasonRef, isDecision bool) (bool, []Predicate) {
	b := a.bounds[x]
	if v >= b.ub {
		return true, nil
	}
	if v < b.lb {
		return false, a.buildConflict(reason, PredLowerBound(x, v+1))
	}

	oldUB := b.ub
	a.pushUpperBoundEntry(x, v, reason, isDecision)

	finalUB := v
	if a.hasHole(x, v) {
		finalUB = a.skipUpperHoles(x, v)
	}

	a.tracker.OnUpperBound(x, b.lb, oldUB, finalUB)
	a.notifyObserver(x, EventUpperBound, b.lb == finalUB)
	return true, nil
}

func (a *Assignments) postEqual(x DomainID, v int32, reason ReasonRef, isDecision bool) (bool, []Predicate) {
	b := a.bounds[x]
	if v < b.lb {
		return false, a.buildConflict(reason, PredLowerBound(x, v+1))
	}
	if v > b.ub {
		return false, a.buildConflict(reason, PredUpperBound(x, v-1))
	}
	if a.hasHole(x, v) {
		return false, a.buildConflict(reason, PredNotEqual(x, v))
	}

	if v > b.lb && v < b.ub {
		// Record a single PredEQ trail entry so both bounds share one trailPos
		// (preserving a unique decision entry at DecisionTrailPos()).
		pos := int32(len(a.trail))
		dl := int32(a.decisionLevel)
		a.bounds[x] = boundPair{lb: v, ub: v}
		a.lbUpdates[x] = append(a.lbUpdates[x], boundUpdate{val: v, level: dl, trailPos: pos})
		a.ubUpdates[x] = append(a.ubUpdates[x], boundUpdate{val: v, level: dl, trailPos: pos})
		a.trail = append(a.trail, TrailEntry{
			Pred:       PredEqual(x, v),
			Reason:     reason,
			Level:      dl,
			IsDecision: isDecision,
		})
		a.tracker.OnLowerBound(x, b.lb, v, b.ub)
		a.tracker.OnUpperBound(x, v, b.ub, v)
		a.notifyObserver(x, EventBounds, true)
		return true, nil
	}

	if v > b.lb {
		a.pushLowerBoundEntry(x, v, reason, isDecision)
		a.tracker.OnLowerBound(x, b.lb, v, b.ub)
		a.notifyObserver(x, EventLowerBound, true)
	} else if v < b.ub {
		a.pushUpperBoundEntry(x, v, reason, isDecision)
		a.tracker.OnUpperBound(x, v, b.ub, v)
		a.notifyObserver(x, EventUpperBound, true)
	}
	return true, nil
}

func (a *Assignments) postNotEqual(x DomainID, v int32, reason ReasonRef, isDecision bool) (bool, []Predicate) {
	b := a.bounds[x]
	if v < b.lb || v > b.ub {
		return true, nil
	}
	if b.lb == v && b.ub == v {
		return false, a.buildConflict(reason, PredLowerBound(x, v), PredUpperBound(x, v))
	}

	if v == b.lb {
		return a.removeLowerBoundary(x, v, b.ub, reason, isDecision)
	}
	if v == b.ub {
		return a.removeUpperBoundary(x, b.lb, v, reason, isDecision)
	}

	if a.hasHole(x, v) {
		return true, nil
	}
	a.pushHoleEntry(x, v, reason, isDecision)
	a.tracker.OnHole(x, v)
	if a.observer != nil {
		a.observer.OnDomainEvent(x, EventRemoval)
	}
	return true, nil
}

// removeLowerBoundary removes v == lb(x) < ub(x). When [x >= v] holds at root
// level 0 (and reason is neither a decision nor a NogoodReason), this delegates
// directly to [x >= v+1]; when [x >= v] holds at a higher level, [x >= v] is
// combined into the explanation to keep learned nogoods sound.
func (a *Assignments) removeLowerBoundary(x DomainID, v, ub int32, reason ReasonRef, isDecision bool) (bool, []Predicate) {
	if !isDecision && !reason.IsNogood() {
		if a.currentLBLevel(x) == 0 {
			return a.postLowerBound(x, v+1, reason, false)
		}
		combined := a.combineReasonWith(reason, PredLowerBound(x, v))
		return a.postLowerBound(x, v+1, combined, false)
	}

	// Zero-copy NogoodReason refers directly to [x != v], and a decision [x != v]
	// must stay [x != v] so negating it yields [x == v] rather than [x <= v].
	// Record [x != v] first, then skip it into an explicit bound entry explained
	// by [x >= v] and every skipped hole.
	a.pushHoleEntry(x, v, reason, isDecision)
	finalLB := a.skipLowerHoles(x, v)
	a.tracker.OnLowerBound(x, v, finalLB, ub)
	a.notifyObserver(x, EventLowerBound, finalLB == ub)
	return true, nil
}

// removeUpperBoundary is the symmetric counterpart of removeLowerBoundary for v == ub(x).
func (a *Assignments) removeUpperBoundary(x DomainID, lb, v int32, reason ReasonRef, isDecision bool) (bool, []Predicate) {
	if !isDecision && !reason.IsNogood() {
		if a.currentUBLevel(x) == 0 {
			return a.postUpperBound(x, v-1, reason, false)
		}
		combined := a.combineReasonWith(reason, PredUpperBound(x, v))
		return a.postUpperBound(x, v-1, combined, false)
	}

	a.pushHoleEntry(x, v, reason, isDecision)
	finalUB := a.skipUpperHoles(x, v)
	a.tracker.OnUpperBound(x, lb, v, finalUB)
	a.notifyObserver(x, EventUpperBound, lb == finalUB)
	return true, nil
}

// skipLowerHoles advances lb(x) past start and every contiguous interior hole,
// pushing a single explicit trail entry [x >= finalLB] explained by [x >= start]
// and every skipped hole [x != h].
func (a *Assignments) skipLowerHoles(x DomainID, start int32) int32 {
	buf := a.reasonBuf[:0]
	buf = append(buf, PredLowerBound(x, start))
	cur := start
	for a.hasHole(x, cur) {
		buf = append(buf, PredNotEqual(x, cur))
		cur++
	}
	a.reasonBuf = buf
	skipReason := a.reasons.Push(buf)
	a.pushLowerBoundEntry(x, cur, skipReason, false)
	return cur
}

// skipUpperHoles retreats ub(x) past start and every contiguous interior hole,
// pushing a single explicit trail entry [x <= finalUB] explained by [x <= start]
// and every skipped hole [x != h].
func (a *Assignments) skipUpperHoles(x DomainID, start int32) int32 {
	buf := a.reasonBuf[:0]
	buf = append(buf, PredUpperBound(x, start))
	cur := start
	for a.hasHole(x, cur) {
		buf = append(buf, PredNotEqual(x, cur))
		cur--
	}
	a.reasonBuf = buf
	skipReason := a.reasons.Push(buf)
	a.pushUpperBoundEntry(x, cur, skipReason, false)
	return cur
}

func (a *Assignments) pushLowerBoundEntry(x DomainID, v int32, reason ReasonRef, isDecision bool) {
	pos := int32(len(a.trail))
	dl := int32(a.decisionLevel)
	a.bounds[x].lb = v
	a.lbUpdates[x] = append(a.lbUpdates[x], boundUpdate{val: v, level: dl, trailPos: pos})
	a.trail = append(a.trail, TrailEntry{
		Pred:       PredLowerBound(x, v),
		Reason:     reason,
		Level:      dl,
		IsDecision: isDecision,
	})
}

func (a *Assignments) pushUpperBoundEntry(x DomainID, v int32, reason ReasonRef, isDecision bool) {
	pos := int32(len(a.trail))
	dl := int32(a.decisionLevel)
	a.bounds[x].ub = v
	a.ubUpdates[x] = append(a.ubUpdates[x], boundUpdate{val: v, level: dl, trailPos: pos})
	a.trail = append(a.trail, TrailEntry{
		Pred:       PredUpperBound(x, v),
		Reason:     reason,
		Level:      dl,
		IsDecision: isDecision,
	})
}

func (a *Assignments) pushHoleEntry(x DomainID, v int32, reason ReasonRef, isDecision bool) {
	pos := int32(len(a.trail))
	dl := int32(a.decisionLevel)
	if a.holes[x] == nil {
		a.holes[x] = make(map[int32]holeStamp, 4)
	}
	a.holes[x][v] = makeHoleStamp(dl, pos)
	a.trail = append(a.trail, TrailEntry{
		Pred:       PredNotEqual(x, v),
		Reason:     reason,
		Level:      dl,
		IsDecision: isDecision,
	})
}

func (a *Assignments) hasHole(x DomainID, v int32) bool {
	m := a.holes[x]
	if len(m) == 0 {
		return false
	}
	_, ok := m[v]
	return ok
}

func (a *Assignments) currentLBLevel(x DomainID) int32 {
	ups := a.lbUpdates[x]
	if len(ups) == 0 {
		return 0
	}
	return ups[len(ups)-1].level
}

func (a *Assignments) currentUBLevel(x DomainID) int32 {
	ups := a.ubUpdates[x]
	if len(ups) == 0 {
		return 0
	}
	return ups[len(ups)-1].level
}

func (a *Assignments) combineReasonWith(reason ReasonRef, extra Predicate) ReasonRef {
	buf := a.reasonBuf[:0]
	if reason != NoReason {
		buf = append(buf, a.reasons.Slice(reason)...)
	}
	buf = append(buf, extra)
	a.reasonBuf = buf
	return a.reasons.Push(buf)
}

func (a *Assignments) buildConflict(reason ReasonRef, extra ...Predicate) []Predicate {
	buf := a.conflictBuf[:0]
	if reason != NoReason && !reason.IsNogood() {
		buf = append(buf, a.reasons.Slice(reason)...)
	}
	buf = append(buf, extra...)
	a.conflictBuf = buf
	return buf
}

func (a *Assignments) notifyObserver(x DomainID, ev DomainEvent, assigned bool) {
	if a.observer == nil {
		return
	}
	if assigned {
		ev |= EventAssign
	}
	a.observer.OnDomainEvent(x, ev)
}

// boundAtLevel returns the bound value at the end of decision level dl,
// binary-searching for the last update with level <= dl.
func boundAtLevel(updates []boundUpdate, initVal, dl int32) int32 {
	if len(updates) == 0 || updates[0].level > dl {
		return initVal
	}
	lo, hi := 0, len(updates)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if updates[mid].level <= dl {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return updates[lo-1].val
}

func affineLowerBound(v IntVar, b boundPair) int32 {
	if v.Scale > 0 {
		return int32(int64(v.Scale)*int64(b.lb) + int64(v.Offset))
	}
	return int32(int64(v.Scale)*int64(b.ub) + int64(v.Offset))
}

func affineUpperBound(v IntVar, b boundPair) int32 {
	if v.Scale > 0 {
		return int32(int64(v.Scale)*int64(b.ub) + int64(v.Offset))
	}
	return int32(int64(v.Scale)*int64(b.lb) + int64(v.Offset))
}
