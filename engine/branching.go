package engine

import (
	"math"
	"slices"
)

// Brancher selects the next search decision predicate from the current
// partial assignment. Returning (NoPredicate, false) signals that all
// variables managed by the brancher are assigned.
//
// Every returned predicate p must be Unknown under a and must strictly shrink
// its variable's domain (both p and p.Not()).
type Brancher interface {
	NextDecision(a *Assignments) (Predicate, bool)
}

// ConflictHook is optionally implemented by branchers that track conflict
// participation per variable (such as VSIDSBrancher).
type ConflictHook interface {
	OnConflictVar(id DomainID)
}

// DecayHook is optionally implemented by branchers that decay variable scores
// after each conflict.
type DecayHook interface {
	OnDecay()
}

// RestartHook is optionally implemented by branchers that react to search
// restarts (such as AlternatingBrancher).
type RestartHook interface {
	OnRestart()
}

// BacktrackHook is optionally implemented by branchers that record saved values
// or restore heap membership when backtracking unassigns variable id (whose
// assigned value prior to backtracking was lastVal).
type BacktrackHook interface {
	OnBacktrack(id DomainID, lastVal int32)
}

// NewVarHook is optionally implemented by branchers that maintain per-variable
// state indexed by DomainID.
type NewVarHook interface {
	OnNewVar(id DomainID)
}

// VSIDSBrancher selects the unassigned variable with the highest conflict-driven
// activity score (using an indexed IntMaxHeap) and optionally reuses its last
// assigned value via integer value-saving.
//
// Decisions are always bound splits (PredUpperBound or PredLowerBound) chosen
// so that both the decision and its negation strictly shrink the domain even on
// wide scheduling ranges.
type VSIDSBrancher struct {
	heap        *IntMaxHeap
	activities  []float64
	activityInc float64
	decay       float64
	phaseSaving bool
	hasSaved    []bool
	savedVal    []int32
	numVars     int
}

// NewVSIDSBrancher creates a VSIDSBrancher with activity decay factor decay
// (defaults to DefaultOptions.VariableDecay if out of (0, 1)) and optional
// integer value-saving.
func NewVSIDSBrancher(decay float64, phaseSaving bool) *VSIDSBrancher {
	if decay <= 0 || decay >= 1 {
		decay = DefaultOptions.VariableDecay
	}
	return &VSIDSBrancher{
		heap:        NewIntMaxHeap(32),
		activities:  make([]float64, 0, 32),
		activityInc: 1.0,
		decay:       decay,
		phaseSaving: phaseSaving,
		hasSaved:    make([]bool, 0, 32),
		savedVal:    make([]int32, 0, 32),
	}
}

// NextDecision picks the highest-activity unassigned domain and returns a
// domain-shrinking bound predicate.
func (b *VSIDSBrancher) NextDecision(a *Assignments) (Predicate, bool) {
	if b.numVars < a.NumDomains() {
		b.syncVars(a.NumDomains())
	}

	if id, ok := b.popUnassigned(a); ok {
		return b.choosePredicate(a, id), true
	}

	// Fallback scan for standalone callers that backtracked without OnBacktrack.
	foundAny := false
	for i := 0; i < a.NumDomains(); i++ {
		if !a.IsAssigned(DomainID(i)) {
			b.heap.PushOrUpdate(i, b.activities[i])
			foundAny = true
		}
	}
	if !foundAny {
		return NoPredicate, false
	}
	id, ok := b.popUnassigned(a)
	if !ok {
		return NoPredicate, false
	}
	return b.choosePredicate(a, id), true
}

// OnNewVar registers a newly created domain variable in the activity heap.
func (b *VSIDSBrancher) OnNewVar(id DomainID) {
	if int(id) >= b.numVars {
		b.syncVars(int(id) + 1)
	}
}

// OnConflictVar bumps the activity score of id and rescales all scores if needed.
func (b *VSIDSBrancher) OnConflictVar(id DomainID) {
	if int(id) >= b.numVars {
		b.syncVars(int(id) + 1)
	}
	b.activities[id] += b.activityInc
	if b.activities[id] > activityRescaleThreshold {
		b.rescaleActivities()
	}
	if b.heap.Contains(int(id)) {
		b.heap.PushOrUpdate(int(id), b.activities[id])
	}
}

// OnDecay scales the activity increment by 1/decay.
func (b *VSIDSBrancher) OnDecay() {
	b.activityInc /= b.decay
}

// OnBacktrack records lastVal for value-saving and re-inserts id into the
// activity heap when backtracking unassigns it.
func (b *VSIDSBrancher) OnBacktrack(id DomainID, lastVal int32) {
	if int(id) >= b.numVars {
		b.syncVars(int(id) + 1)
	}
	if b.phaseSaving {
		b.hasSaved[id] = true
		b.savedVal[id] = lastVal
	}
	if !b.heap.Contains(int(id)) {
		b.heap.PushOrUpdate(int(id), b.activities[id])
	}
}

func (b *VSIDSBrancher) popUnassigned(a *Assignments) (DomainID, bool) {
	for {
		raw, ok := b.heap.Peek()
		if !ok {
			return NoDomain, false
		}
		id := DomainID(raw)
		if a.IsAssigned(id) {
			b.heap.Pop()
			continue
		}
		// Keep id at the root in O(1) because a bound split may leave an integer domain unassigned.
		return id, true
	}
}

// choosePredicate returns a bound split over [lb, ub] using saved value sv when
// valid: sv == ub branches on [x >= ub] (negation [x <= ub-1]), while sv < ub
// branches on [x <= sv] (negation [x >= sv+1]), so both branches strictly shrink
// the domain.
func (b *VSIDSBrancher) choosePredicate(a *Assignments, id DomainID) Predicate {
	lb, ub := a.LowerBound(id), a.UpperBound(id)
	if b.phaseSaving && b.hasSaved[id] {
		sv := b.savedVal[id]
		if sv >= lb && sv <= ub && a.Contains(id, sv) {
			if sv == ub {
				return PredLowerBound(id, ub)
			}
			return PredUpperBound(id, sv)
		}
	}
	return PredUpperBound(id, lb)
}

func (b *VSIDSBrancher) syncVars(n int) {
	b.heap.Grow(n)
	for i := b.numVars; i < n; i++ {
		b.activities = append(b.activities, 0)
		b.hasSaved = append(b.hasSaved, false)
		b.savedVal = append(b.savedVal, 0)
		b.heap.PushOrUpdate(i, 0)
	}
	b.numVars = n
}

func (b *VSIDSBrancher) rescaleActivities() {
	for i := range b.activities {
		b.activities[i] *= activityRescaleFactor
		if b.heap.Contains(i) {
			b.heap.PushOrUpdate(i, b.activities[i])
		}
	}
	b.activityInc *= activityRescaleFactor
}

// FirstFailBrancher returns a Brancher that picks the unassigned variable in
// vars with the smallest estimated domain size (ties broken by slice order)
// and branches on x <= lb(x). If vars is empty, all domains in Assignments are
// considered.
func FirstFailBrancher(vars []IntVar) Brancher {
	return &firstFailBrancher{vars: slices.Clone(vars)}
}

type firstFailBrancher struct {
	vars []IntVar
}

func (b *firstFailBrancher) NextDecision(a *Assignments) (Predicate, bool) {
	bestSize := int64(math.MaxInt64)
	var bestVar IntVar
	found := false

	if len(b.vars) > 0 {
		for _, v := range b.vars {
			if v.IsConst() || a.VarIsAssigned(v) {
				continue
			}
			sz := a.VarDomainSizeEstimate(v)
			if sz < bestSize {
				bestSize = sz
				bestVar = v
				found = true
				if sz == 2 {
					break
				}
			}
		}
	} else {
		for i := 0; i < a.NumDomains(); i++ {
			id := DomainID(i)
			if a.IsAssigned(id) {
				continue
			}
			sz := a.DomainSizeEstimate(id)
			if sz < bestSize {
				bestSize = sz
				bestVar = NewIntVar(id)
				found = true
				if sz == 2 {
					break
				}
			}
		}
	}
	if !found {
		return NoPredicate, false
	}
	return bestVar.LE(a.VarLowerBound(bestVar)), true
}

// SmallestMinBrancher returns a Brancher that picks the unassigned variable in
// vars with the smallest current lower bound (ties broken by slice order) and
// branches on x <= lb(x). If vars is empty, all domains in Assignments are
// considered.
func SmallestMinBrancher(vars []IntVar) Brancher {
	return &smallestMinBrancher{vars: slices.Clone(vars)}
}

type smallestMinBrancher struct {
	vars []IntVar
}

func (b *smallestMinBrancher) NextDecision(a *Assignments) (Predicate, bool) {
	var bestLB int32
	var bestVar IntVar
	found := false

	if len(b.vars) > 0 {
		for _, v := range b.vars {
			if v.IsConst() || a.VarIsAssigned(v) {
				continue
			}
			lb := a.VarLowerBound(v)
			if !found || lb < bestLB {
				bestLB = lb
				bestVar = v
				found = true
			}
		}
	} else {
		for i := 0; i < a.NumDomains(); i++ {
			id := DomainID(i)
			if a.IsAssigned(id) {
				continue
			}
			lb := a.LowerBound(id)
			if !found || lb < bestLB {
				bestLB = lb
				bestVar = NewIntVar(id)
				found = true
			}
		}
	}
	if !found {
		return NoPredicate, false
	}
	return bestVar.LE(bestLB), true
}

// LexicographicBrancher returns a Brancher that picks the first unassigned
// variable in vars and branches on x <= lb(x). If vars is empty, domains are
// scanned in DomainID order.
func LexicographicBrancher(vars []IntVar) Brancher {
	return &lexicographicBrancher{vars: slices.Clone(vars)}
}

type lexicographicBrancher struct {
	vars []IntVar
}

func (b *lexicographicBrancher) NextDecision(a *Assignments) (Predicate, bool) {
	if len(b.vars) > 0 {
		for _, v := range b.vars {
			if v.IsConst() || a.VarIsAssigned(v) {
				continue
			}
			return v.LE(a.VarLowerBound(v)), true
		}
		return NoPredicate, false
	}
	for i := 0; i < a.NumDomains(); i++ {
		id := DomainID(i)
		if !a.IsAssigned(id) {
			return PredUpperBound(id, a.LowerBound(id)), true
		}
	}
	return NoPredicate, false
}

// AlternatingBrancher returns a Brancher that alternates between primary and
// secondary on every restart, while forwarding all solver lifecycle hooks
// (activity bumps, decay, backtracks, new variables) to both children.
func AlternatingBrancher(primary, secondary Brancher) Brancher {
	return &alternatingBrancher{
		primary:   primary,
		secondary: secondary,
	}
}

type alternatingBrancher struct {
	primary      Brancher
	secondary    Brancher
	useSecondary bool
}

func (b *alternatingBrancher) NextDecision(a *Assignments) (Predicate, bool) {
	if b.useSecondary {
		return b.secondary.NextDecision(a)
	}
	return b.primary.NextDecision(a)
}

func (b *alternatingBrancher) OnRestart() {
	b.useSecondary = !b.useSecondary
	if h, ok := b.primary.(RestartHook); ok {
		h.OnRestart()
	}
	if h, ok := b.secondary.(RestartHook); ok {
		h.OnRestart()
	}
}

func (b *alternatingBrancher) OnConflictVar(id DomainID) {
	if h, ok := b.primary.(ConflictHook); ok {
		h.OnConflictVar(id)
	}
	if h, ok := b.secondary.(ConflictHook); ok {
		h.OnConflictVar(id)
	}
}

func (b *alternatingBrancher) OnDecay() {
	if h, ok := b.primary.(DecayHook); ok {
		h.OnDecay()
	}
	if h, ok := b.secondary.(DecayHook); ok {
		h.OnDecay()
	}
}

func (b *alternatingBrancher) OnBacktrack(id DomainID, lastVal int32) {
	if h, ok := b.primary.(BacktrackHook); ok {
		h.OnBacktrack(id, lastVal)
	}
	if h, ok := b.secondary.(BacktrackHook); ok {
		h.OnBacktrack(id, lastVal)
	}
}

func (b *alternatingBrancher) OnNewVar(id DomainID) {
	if h, ok := b.primary.(NewVarHook); ok {
		h.OnNewVar(id)
	}
	if h, ok := b.secondary.(NewVarHook); ok {
		h.OnNewVar(id)
	}
}
