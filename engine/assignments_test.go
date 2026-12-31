package engine

import (
	"math"
	"math/rand"
	"slices"
	"testing"
)

type recordingObserver struct {
	events []observedEvent
}

type observedEvent struct {
	id DomainID
	ev DomainEvent
}

func (o *recordingObserver) OnDomainEvent(id DomainID, ev DomainEvent) {
	o.events = append(o.events, observedEvent{id: id, ev: ev})
}

func TestAssignmentsQueriesAndAffineViews(t *testing.T) {
	a := NewAssignments()
	x := a.NewDomain(2, 10)
	if a.NumDomains() != 1 {
		t.Fatalf("NumDomains() = %d, want 1", a.NumDomains())
	}
	if a.LowerBound(x) != 2 || a.UpperBound(x) != 10 || a.InitLowerBound(x) != 2 || a.InitUpperBound(x) != 10 {
		t.Fatalf("unexpected initial bounds")
	}
	if a.IsAssigned(x) || a.DomainSizeEstimate(x) != 9 {
		t.Fatalf("unexpected initial assignment/size state")
	}

	// Affine views: pos = 2*x + 1 (domain [5, 21]), neg = -3*x + 10 (domain [-20, 4]), c = 7.
	pos := NewIntVar(x).ScaleBy(2).OffsetBy(1)
	neg := NewIntVar(x).ScaleBy(-3).OffsetBy(10)
	c := ConstVar(7)

	if a.VarLowerBound(pos) != 5 || a.VarUpperBound(pos) != 21 || a.VarInitLowerBound(pos) != 5 || a.VarInitUpperBound(pos) != 21 {
		t.Fatalf("pos bounds = [%d, %d]", a.VarLowerBound(pos), a.VarUpperBound(pos))
	}
	if a.VarLowerBound(neg) != -20 || a.VarUpperBound(neg) != 4 || a.VarInitLowerBound(neg) != -20 || a.VarInitUpperBound(neg) != 4 {
		t.Fatalf("neg bounds = [%d, %d]", a.VarLowerBound(neg), a.VarUpperBound(neg))
	}
	if !a.VarContains(pos, 7) || a.VarContains(pos, 8) || !a.VarContains(neg, -2) || a.VarContains(neg, -1) {
		t.Fatalf("VarContains failed for scaled views")
	}
	if a.VarDomainSizeEstimate(pos) != 9 || a.VarDomainSizeEstimate(neg) != 9 || a.VarDomainSizeEstimate(c) != 1 {
		t.Fatalf("VarDomainSizeEstimate failed")
	}
	if !a.VarIsAssigned(c) || a.VarValue(c) != 7 || !a.VarContains(c, 7) || a.VarContains(c, 8) {
		t.Fatalf("ConstVar queries failed")
	}

	// Assign x = 5 and check values.
	ok, conflict := a.Post(PredEqual(x, 5), NoReason)
	if !ok || conflict != nil {
		t.Fatalf("Post([x == 5]) failed: %v", conflict)
	}
	if !a.IsAssigned(x) || a.Value(x) != 5 || !a.VarIsAssigned(pos) || a.VarValue(pos) != 11 || a.VarValue(neg) != -5 {
		t.Fatalf("assigned values mismatch")
	}
}

func TestAssignmentsLiftedConflicts(t *testing.T) {
	a := NewAssignments()
	x := a.NewDomain(0, 10)
	y := a.NewDomain(0, 10)

	a.NewDecisionLevel()
	a.PostDecision(PredUpperBound(x, 4)) // x in [0, 4]
	a.PostDecision(PredLowerBound(x, 2)) // x in [2, 4]
	a.PostDecision(PredNotEqual(x, 3))   // hole at 3
	a.PostDecision(PredLowerBound(y, 1))

	r := a.Reasons().PushSingle(PredLowerBound(y, 1))

	// 1. [x >= 7] when ub=4 -> lifted negation is [x <= 6] (not [x <= 4]!).
	ok, conflict := a.Post(PredLowerBound(x, 7), r)
	if ok || !slices.Equal(conflict, []Predicate{PredLowerBound(y, 1), PredUpperBound(x, 6)}) {
		t.Fatalf("GE conflict = (%v, %v), want [y>=1, x<=6]", ok, conflict)
	}

	// 2. [x <= 0] when lb=2 -> lifted negation is [x >= 1] (not [x >= 2]!).
	ok, conflict = a.Post(PredUpperBound(x, 0), r)
	if ok || !slices.Equal(conflict, []Predicate{PredLowerBound(y, 1), PredLowerBound(x, 1)}) {
		t.Fatalf("LE conflict = (%v, %v), want [y>=1, x>=1]", ok, conflict)
	}

	// 3. [x == 3] when 3 is a hole -> lifted negation is [x != 3].
	ok, conflict = a.Post(PredEqual(x, 3), r)
	if ok || !slices.Equal(conflict, []Predicate{PredLowerBound(y, 1), PredNotEqual(x, 3)}) {
		t.Fatalf("EQ hole conflict = (%v, %v), want [y>=1, x!=3]", ok, conflict)
	}

	// 4. [x == 0] when lb=2 -> lifted negation is [x >= 1].
	ok, conflict = a.Post(PredEqual(x, 0), r)
	if ok || !slices.Equal(conflict, []Predicate{PredLowerBound(y, 1), PredLowerBound(x, 1)}) {
		t.Fatalf("EQ below-lb conflict = (%v, %v), want [y>=1, x>=1]", ok, conflict)
	}

	// 5. [x == 8] when ub=4 -> lifted negation is [x <= 7].
	ok, conflict = a.Post(PredEqual(x, 8), r)
	if ok || !slices.Equal(conflict, []Predicate{PredLowerBound(y, 1), PredUpperBound(x, 7)}) {
		t.Fatalf("EQ above-ub conflict = (%v, %v), want [y>=1, x<=7]", ok, conflict)
	}

	// 6. Removing singleton value -> [x >= 2] ∧ [x <= 2].
	a.PostDecision(PredUpperBound(x, 2)) // x == 2
	ok, conflict = a.Post(PredNotEqual(x, 2), r)
	if ok || !slices.Equal(conflict, []Predicate{PredLowerBound(y, 1), PredLowerBound(x, 2), PredUpperBound(x, 2)}) {
		t.Fatalf("NE singleton conflict = (%v, %v)", ok, conflict)
	}

	// 7. NogoodReason conflict omits nogood literals (caller expands them).
	ok, conflict = a.Post(PredLowerBound(x, 5), NogoodReason(9, 0))
	if ok || !slices.Equal(conflict, []Predicate{PredUpperBound(x, 4)}) {
		t.Fatalf("NogoodReason conflict = (%v, %v), want [x<=4]", ok, conflict)
	}

	// 8. FalsePredicate conflict returns eager reason.
	ok, conflict = a.Post(FalsePredicate, r)
	if ok || !slices.Equal(conflict, []Predicate{PredLowerBound(y, 1)}) {
		t.Fatalf("FalsePredicate conflict = (%v, %v), want [y>=1]", ok, conflict)
	}
}

func TestAssignmentsHoleSkippingAndBacktrack(t *testing.T) {
	a := NewAssignments()
	obs := &recordingObserver{}
	a.SetObserver(obs)
	x := a.NewDomain(0, 10)

	// Level 1: remove interior holes 3, 4, 5 and 7, 8.
	a.NewDecisionLevel()
	for _, h := range []int32{3, 4, 5, 7, 8} {
		ok, _ := a.Post(PredNotEqual(x, h), NoReason)
		if !ok {
			t.Fatalf("failed to post hole %d", h)
		}
	}

	// Level 2: post [x >= 3]. Must push [x >= 3] AND a separate skip entry [x >= 6]
	// whose reason is {[x >= 3], [x != 3], [x != 4], [x != 5]}.
	a.NewDecisionLevel()
	beforeLen := a.TrailLen()
	ok, _ := a.PostDecision(PredLowerBound(x, 3))
	if !ok {
		t.Fatalf("PostDecision([x >= 3]) failed")
	}
	if a.LowerBound(x) != 6 {
		t.Fatalf("LowerBound = %d, want 6 after skipping 3,4,5", a.LowerBound(x))
	}
	if a.TrailLen() != beforeLen+2 {
		t.Fatalf("expected 2 trail entries (bound + skip), got %d", a.TrailLen()-beforeLen)
	}
	eBound := a.TrailEntryAt(beforeLen)
	eSkip := a.TrailEntryAt(beforeLen + 1)
	if eBound.Pred != PredLowerBound(x, 3) || !eBound.IsDecision {
		t.Fatalf("unexpected bound entry: %+v", eBound)
	}
	if eSkip.Pred != PredLowerBound(x, 6) || eSkip.IsDecision {
		t.Fatalf("unexpected skip entry: %+v", eSkip)
	}
	wantSkipReason := []Predicate{
		PredLowerBound(x, 3),
		PredNotEqual(x, 3),
		PredNotEqual(x, 4),
		PredNotEqual(x, 5),
	}
	if got := a.Reasons().Slice(eSkip.Reason); !slices.Equal(got, wantSkipReason) {
		t.Fatalf("skip reason = %v, want %v", got, wantSkipReason)
	}

	// Now post [x <= 8]. Must skip 8 and 7 down to 6, assigning x = 6!
	obs.events = nil
	beforeUB := a.TrailLen()
	ok, _ = a.PostDecision(PredUpperBound(x, 8))
	if !ok || !a.IsAssigned(x) || a.Value(x) != 6 {
		t.Fatalf("after [x <= 8]: ok=%v bounds=[%d, %d]", ok, a.LowerBound(x), a.UpperBound(x))
	}
	if a.TrailLen() != beforeUB+2 {
		t.Fatalf("expected 2 trail entries for UB skip, got %d", a.TrailLen()-beforeUB)
	}
	eUBSkip := a.TrailEntryAt(beforeUB + 1)
	wantUBReason := []Predicate{
		PredUpperBound(x, 8),
		PredNotEqual(x, 8),
		PredNotEqual(x, 7),
	}
	if got := a.Reasons().Slice(eUBSkip.Reason); !slices.Equal(got, wantUBReason) {
		t.Fatalf("UB skip reason = %v, want %v", got, wantUBReason)
	}
	if len(obs.events) != 1 || obs.events[0].ev != (EventUpperBound|EventAssign) {
		t.Fatalf("observer events = %+v, want EventUpperBound|EventAssign", obs.events)
	}

	// Backtrack to level 1: bounds return to [0, 10] with holes intact.
	a.BacktrackTo(1)
	if a.LowerBound(x) != 0 || a.UpperBound(x) != 10 {
		t.Fatalf("after backtrack(1): bounds=[%d, %d]", a.LowerBound(x), a.UpperBound(x))
	}
	for _, h := range []int32{3, 4, 5, 7, 8} {
		if a.Contains(x, h) {
			t.Fatalf("hole %d lost at level 1", h)
		}
	}

	// Backtrack to level 0: all holes removed.
	a.BacktrackTo(0)
	for v := int32(0); v <= 10; v++ {
		if !a.Contains(x, v) {
			t.Fatalf("value %d missing at level 0", v)
		}
	}
}

func TestAssignmentsBoundaryNotEqualSoundness(t *testing.T) {
	a := NewAssignments()
	x := a.NewDomain(0, 10)
	y := a.NewDomain(0, 10)

	// Case 1: boundary [x != 0] at level 0 delegates directly to [x >= 1].
	ok, _ := a.Post(PredNotEqual(x, 0), NoReason)
	if !ok || a.LowerBound(x) != 1 || a.TrailLen() != 1 || a.TrailEntryAt(0).Pred != PredLowerBound(x, 1) {
		t.Fatalf("level-0 boundary NE delegation failed: lb=%d trail=%v", a.LowerBound(x), a.trail)
	}

	// Case 2: boundary [x != 5] when [x >= 5] was established at level 1 (> 0)
	// with an eager propagator reason {[y >= 2]}. The resulting [x >= 6] entry
	// MUST include [x >= 5] in its reason.
	a.NewDecisionLevel() // level 1
	a.PostDecision(PredLowerBound(x, 5))
	a.PostDecision(PredLowerBound(y, 2))

	a.NewDecisionLevel() // level 2
	r := a.Reasons().PushSingle(PredLowerBound(y, 2))
	posBefore := a.TrailLen()
	ok, _ = a.Post(PredNotEqual(x, 5), r)
	if !ok || a.LowerBound(x) != 6 {
		t.Fatalf("level-2 boundary NE failed: ok=%v lb=%d", ok, a.LowerBound(x))
	}
	e := a.TrailEntryAt(posBefore)
	wantReason := []Predicate{PredLowerBound(y, 2), PredLowerBound(x, 5)}
	if e.Pred != PredLowerBound(x, 6) || !slices.Equal(a.Reasons().Slice(e.Reason), wantReason) {
		t.Fatalf("boundary NE entry=%+v reason=%v, want [x>=6] with %v", e, a.Reasons().Slice(e.Reason), wantReason)
	}

	// Case 3: boundary [x != 6] with NogoodReason at level 2 keeps zero-copy
	// NogoodReason on [x != 6] and explains [x >= 7] with {[x >= 6], [x != 6]}.
	ngRef := NogoodReason(12, 1)
	posBefore = a.TrailLen()
	ok, _ = a.Post(PredNotEqual(x, 6), ngRef)
	if !ok || a.LowerBound(x) != 7 || a.TrailLen() != posBefore+2 {
		t.Fatalf("NogoodReason boundary NE failed: lb=%d added=%d", a.LowerBound(x), a.TrailLen()-posBefore)
	}
	e1 := a.TrailEntryAt(posBefore)
	e2 := a.TrailEntryAt(posBefore + 1)
	if e1.Pred != PredNotEqual(x, 6) || e1.Reason != ngRef {
		t.Fatalf("unexpected e1: %+v", e1)
	}
	if e2.Pred != PredLowerBound(x, 7) || !slices.Equal(a.Reasons().Slice(e2.Reason), []Predicate{PredLowerBound(x, 6), PredNotEqual(x, 6)}) {
		t.Fatalf("unexpected e2: %+v reason=%v", e2, a.Reasons().Slice(e2.Reason))
	}

	// Backtracking to level 1 cleanly restores lb=5 and deletes hole 6.
	a.BacktrackTo(1)
	if a.LowerBound(x) != 5 || !a.Contains(x, 5) || !a.Contains(x, 6) {
		t.Fatalf("backtrack after boundary NE corrupted domain: lb=%d", a.LowerBound(x))
	}

	// Case 4: PostDecision(PredNotEqual(x, lb/ub)) at level-0 bound MUST preserve
	// [x != v] at DecisionTrailPos() (critical for SolveWithAssumptions UNSAT cores).
	a.BacktrackTo(0)
	z := a.NewDomain(0, 10)
	a.NewDecisionLevel()
	decPos := a.DecisionTrailPos()
	ok, _ = a.PostDecision(PredNotEqual(z, 0))
	if !ok || a.LowerBound(z) != 1 {
		t.Fatalf("PostDecision([z != 0]) failed: ok=%v lb=%d", ok, a.LowerBound(z))
	}
	if e := a.TrailEntryAt(decPos); e.Pred != PredNotEqual(z, 0) || !e.IsDecision {
		t.Fatalf("decision at lb=0 was rewritten to %+v, want [z != 0] IsDecision=true", e)
	}
	a.BacktrackTo(0)
	a.NewDecisionLevel()
	decPos = a.DecisionTrailPos()
	ok, _ = a.PostDecision(PredNotEqual(z, 10))
	if !ok || a.UpperBound(z) != 9 {
		t.Fatalf("PostDecision([z != 10]) failed: ok=%v ub=%d", ok, a.UpperBound(z))
	}
	if e := a.TrailEntryAt(decPos); e.Pred != PredNotEqual(z, 10) || !e.IsDecision {
		t.Fatalf("decision at ub=10 was rewritten to %+v, want [z != 10] IsDecision=true", e)
	}

	// Case 5: Symmetric upper-boundary NE (level-0 delegation, level > 0 eager combined, NogoodReason).
	a.BacktrackTo(0)
	u := a.NewDomain(0, 10)
	pos0 := a.TrailLen()
	ok, _ = a.Post(PredNotEqual(u, 10), NoReason)
	if !ok || a.UpperBound(u) != 9 || a.TrailEntryAt(pos0).Pred != PredUpperBound(u, 9) {
		t.Fatalf("level-0 upper boundary NE failed: ub=%d entry=%+v", a.UpperBound(u), a.TrailEntryAt(pos0))
	}
	a.NewDecisionLevel()
	a.PostDecision(PredUpperBound(u, 6))
	a.PostDecision(PredLowerBound(y, 3))
	a.NewDecisionLevel()
	ru := a.Reasons().PushSingle(PredLowerBound(y, 3))
	pos1 := a.TrailLen()
	ok, _ = a.Post(PredNotEqual(u, 6), ru)
	if !ok || a.UpperBound(u) != 5 {
		t.Fatalf("level-2 upper boundary NE failed: ub=%d", a.UpperBound(u))
	}
	wantUpperReason := []Predicate{PredLowerBound(y, 3), PredUpperBound(u, 6)}
	if eu := a.TrailEntryAt(pos1); eu.Pred != PredUpperBound(u, 5) || !slices.Equal(a.Reasons().Slice(eu.Reason), wantUpperReason) {
		t.Fatalf("upper boundary NE entry=%+v reason=%v", eu, a.Reasons().Slice(eu.Reason))
	}
	ngRefUB := NogoodReason(22, 0)
	pos2 := a.TrailLen()
	ok, _ = a.Post(PredNotEqual(u, 5), ngRefUB)
	if !ok || a.UpperBound(u) != 4 || a.TrailLen() != pos2+2 {
		t.Fatalf("NogoodReason upper boundary NE failed: ub=%d added=%d", a.UpperBound(u), a.TrailLen()-pos2)
	}
	if eu1 := a.TrailEntryAt(pos2); eu1.Pred != PredNotEqual(u, 5) || eu1.Reason != ngRefUB {
		t.Fatalf("unexpected upper NogoodReason entry: %+v", eu1)
	}
	a.BacktrackTo(1)
	if a.UpperBound(u) != 6 || !a.Contains(u, 6) || !a.Contains(u, 5) {
		t.Fatalf("backtrack after upper boundary NE corrupted domain: ub=%d", a.UpperBound(u))
	}
}

func TestAssignmentsInteriorEqualDecision(t *testing.T) {
	a := NewAssignments()
	obs := &recordingObserver{}
	a.SetObserver(obs)
	x := a.NewDomain(0, 10)

	idGE := a.Tracker().Track(PredLowerBound(x, 5), 0, 10)
	idLE := a.Tracker().Track(PredUpperBound(x, 5), 0, 10)
	idEQ := a.Tracker().Track(PredEqual(x, 5), 0, 10)
	idNE3 := a.Tracker().Track(PredNotEqual(x, 3), 0, 10)
	idNE7 := a.Tracker().Track(PredNotEqual(x, 7), 0, 10)

	a.NewDecisionLevel()
	decPos := a.DecisionTrailPos()
	ok, conflict := a.PostDecision(PredEqual(x, 5))
	if !ok || conflict != nil {
		t.Fatalf("PostDecision([x == 5]) failed: %v", conflict)
	}

	// Must produce exactly ONE IsDecision entry at DecisionTrailPos().
	if a.TrailLen() != decPos+1 {
		t.Fatalf("expected 1 trail entry for interior PredEQ decision, got %d", a.TrailLen()-decPos)
	}
	e := a.TrailEntryAt(decPos)
	if e.Pred != PredEqual(x, 5) || !e.IsDecision || e.Reason != NoReason {
		t.Fatalf("unexpected decision entry: %+v", e)
	}

	// UpdateInfo for GE, LE, EQ, and NE must all resolve to (1, decPos, true).
	for _, p := range []Predicate{
		PredLowerBound(x, 5), PredLowerBound(x, 2),
		PredUpperBound(x, 5), PredUpperBound(x, 8),
		PredEqual(x, 5), PredNotEqual(x, 3), PredNotEqual(x, 7),
	} {
		if dl, pos, infoOK := a.UpdateInfo(p); !infoOK || dl != 1 || pos != int32(decPos) {
			t.Fatalf("UpdateInfo(%v) = (%d, %d, %v), want (1, %d, true)", p, dl, pos, infoOK, decPos)
		}
	}

	// Tracker must fire GE5, LE5, EQ5, NE3, NE7; observer must receive EventBounds|EventAssign.
	notified := make(map[PredicateID]bool)
	for _, id := range a.Tracker().DrainPending(nil) {
		notified[id] = true
	}
	for _, wantID := range []PredicateID{idGE, idLE, idEQ, idNE3, idNE7} {
		if !notified[wantID] {
			t.Fatalf("tracker missed notification for %v", a.Tracker().PredicateOf(wantID))
		}
	}
	if len(obs.events) != 1 || obs.events[0].ev != (EventBounds|EventAssign) {
		t.Fatalf("observer events = %+v, want [EventBounds|EventAssign]", obs.events)
	}

	// Backtrack must restore both bounds cleanly.
	a.BacktrackTo(0)
	if a.LowerBound(x) != 0 || a.UpperBound(x) != 10 {
		t.Fatalf("after backtrack(0): bounds=[%d, %d], want [0, 10]", a.LowerBound(x), a.UpperBound(x))
	}

	// NewDomain must reject sentinel bounds.
	for _, bad := range [][2]int32{{math.MinInt32, 0}, {0, math.MaxInt32}, {5, 4}} {
		func() {
			defer func() {
				if recover() == nil {
					t.Fatalf("NewDomain(%d, %d) did not panic", bad[0], bad[1])
				}
			}()
			a.NewDomain(bad[0], bad[1])
		}()
	}
}

func TestAssignmentsUpdateInfoAndLevelBounds(t *testing.T) {
	a := NewAssignments()
	x := a.NewDomain(0, 10)

	// Initial facts resolve at level 0, trailPos -1.
	if dl, pos, ok := a.UpdateInfo(PredLowerBound(x, 0)); !ok || dl != 0 || pos != -1 {
		t.Fatalf("initial GE info = (%d, %d, %v)", dl, pos, ok)
	}
	if dl, pos, ok := a.UpdateInfo(PredNotEqual(x, -1)); !ok || dl != 0 || pos != -1 {
		t.Fatalf("out-of-init-range NE info = (%d, %d, %v)", dl, pos, ok)
	}
	if dl, pos, ok := a.UpdateInfo(TruePredicate); !ok || dl != 0 || pos != -1 {
		t.Fatalf("TruePredicate info = (%d, %d, %v)", dl, pos, ok)
	}
	if _, _, ok := a.UpdateInfo(FalsePredicate); ok {
		t.Fatalf("FalsePredicate reported ok=true")
	}

	// Level 1: [x >= 3] at pos 0, hole [x != 5] at pos 1.
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(x, 3))
	a.Post(PredNotEqual(x, 5), NoReason)

	// Level 2: [x >= 7] at pos 2, [x <= 7] at pos 3 (so x == 7).
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(x, 7))
	a.Post(PredUpperBound(x, 7), NoReason)

	// Lifted [x >= 2] became true at level 1, pos 0 (via [x >= 3]).
	if dl, pos, ok := a.UpdateInfo(PredLowerBound(x, 2)); !ok || dl != 1 || pos != 0 {
		t.Fatalf("UpdateInfo([x>=2]) = (%d, %d, %v), want (1, 0, true)", dl, pos, ok)
	}
	// [x != 5] checks holes[x] FIRST -> level 1, pos 1 (NOT level 2 pos 2!).
	if dl, pos, ok := a.UpdateInfo(PredNotEqual(x, 5)); !ok || dl != 1 || pos != 1 {
		t.Fatalf("UpdateInfo([x!=5]) = (%d, %d, %v), want (1, 1, true)", dl, pos, ok)
	}
	// [x != 4] was never a hole, became true when lb crossed 4 at level 2, pos 2.
	if dl, pos, ok := a.UpdateInfo(PredNotEqual(x, 4)); !ok || dl != 2 || pos != 2 {
		t.Fatalf("UpdateInfo([x!=4]) = (%d, %d, %v), want (2, 2, true)", dl, pos, ok)
	}
	// [x == 7] became true at the later of lb>=7 (pos 2) and ub<=7 (pos 3) -> (2, 3).
	if dl, pos, ok := a.UpdateInfo(PredEqual(x, 7)); !ok || dl != 2 || pos != 3 {
		t.Fatalf("UpdateInfo([x==7]) = (%d, %d, %v), want (2, 3, true)", dl, pos, ok)
	}
	// Level-indexed bound queries before backtracking.
	if a.LowerBoundAtLevel(x, 0) != 0 || a.LowerBoundAtLevel(x, 1) != 3 || a.LowerBoundAtLevel(x, 2) != 7 {
		t.Fatalf("LowerBoundAtLevel mismatch: %d, %d, %d",
			a.LowerBoundAtLevel(x, 0), a.LowerBoundAtLevel(x, 1), a.LowerBoundAtLevel(x, 2))
	}
	if a.UpperBoundAtLevel(x, 0) != 10 || a.UpperBoundAtLevel(x, 1) != 10 || a.UpperBoundAtLevel(x, 2) != 7 {
		t.Fatalf("UpperBoundAtLevel mismatch")
	}
	if !a.ContainsAtLevel(x, 5, 0) || a.ContainsAtLevel(x, 5, 1) || !a.ContainsAtLevel(x, 4, 1) || a.ContainsAtLevel(x, 4, 2) {
		t.Fatalf("ContainsAtLevel mismatch")
	}
	if a.DecisionTrailPos() != 2 || a.DecisionTrailPosAt(1) != 0 || a.DecisionTrailPosAt(0) != -1 {
		t.Fatalf("DecisionTrailPos mismatch")
	}
}

// TestAssignmentsRandomizedInvariants stress-tests Posts, hole skipping, lifted
// conflicts, UpdateInfo acyclicity, level bound queries, and backtracking
// against an exact per-value set oracle.
func TestAssignmentsRandomizedInvariants(t *testing.T) {
	rng := rand.New(rand.NewSource(12345))
	a := NewAssignments()

	const numVars = 5
	const loVal, hiVal int32 = -6, 6

	type varOracle struct {
		vals map[int32]bool
	}
	cloneOracle := func(s []varOracle) []varOracle {
		out := make([]varOracle, len(s))
		for i := range s {
			m := make(map[int32]bool, len(s[i].vals))
			for k, v := range s[i].vals {
				m[k] = v
			}
			out[i] = varOracle{vals: m}
		}
		return out
	}

	oracle := make([]varOracle, numVars)
	for i := 0; i < numVars; i++ {
		a.NewDomain(loVal, hiVal)
		m := make(map[int32]bool)
		for v := loVal; v <= hiVal; v++ {
			m[v] = true
		}
		oracle[i] = varOracle{vals: m}
	}

	// Track a few predicates to exercise integrated PredicateTracker sync.
	for i := 0; i < numVars; i++ {
		x := DomainID(i)
		a.Tracker().Track(PredLowerBound(x, 0), loVal, hiVal)
		a.Tracker().Track(PredUpperBound(x, 0), loVal, hiVal)
		a.Tracker().Track(PredEqual(x, 0), loVal, hiVal)
		a.Tracker().Track(PredNotEqual(x, 0), loVal, hiVal)
	}

	var snapshots [][]varOracle

	for step := 0; step < 3000; step++ {
		op := rng.Intn(100)
		switch {
		case op < 70: // Post a random predicate.
			x := DomainID(rng.Intn(numVars))
			kind := PredicateKind(rng.Intn(4))
			v := loVal - 2 + int32(rng.Intn(int(hiVal-loVal)+5))
			p := NewPredicate(x, kind, v)

			// Compute expected result on oracle.
			remaining := make(map[int32]bool)
			for val := range oracle[x].vals {
				keep := false
				switch kind {
				case PredGE:
					keep = val >= v
				case PredLE:
					keep = val <= v
				case PredEQ:
					keep = val == v
				case PredNE:
					keep = val != v
				}
				if keep {
					remaining[val] = true
				}
			}

			var ok bool
			var conflict []Predicate
			switch rng.Intn(4) {
			case 0:
				ok, conflict = a.PostDecision(p)
			case 1:
				ok, conflict = a.Post(p, NogoodReason(uint32(step), 0))
			case 2:
				// Exercise eager ReasonRef using an already-true trail predicate if present.
				ref := NoReason
				if a.TrailLen() > 0 {
					ref = a.Reasons().PushSingle(a.TrailEntryAt(rng.Intn(a.TrailLen())).Pred)
				}
				ok, conflict = a.Post(p, ref)
			default:
				ok, conflict = a.Post(p, NoReason)
			}

			if len(remaining) == 0 {
				if ok {
					t.Fatalf("step %d: Post(%v) succeeded on empty resulting domain", step, p)
				}
				// Every predicate in the lifted conflict must be currently true!
				for _, cp := range conflict {
					if !a.IsTrue(cp) {
						t.Fatalf("step %d: conflict literal %v is not true (eval=%v)", step, cp, a.Eval(cp))
					}
					if _, _, infoOK := a.UpdateInfo(cp); !infoOK {
						t.Fatalf("step %d: UpdateInfo failed for conflict literal %v", step, cp)
					}
				}
			} else {
				if !ok {
					t.Fatalf("step %d: Post(%v) unexpectedly conflicted: %v", step, p, conflict)
				}
				oracle[x].vals = remaining
			}

			// Verify pending tracker notifications are all currently true.
			for _, id := range a.Tracker().DrainPending(nil) {
				tp := a.Tracker().PredicateOf(id)
				if !a.IsTrue(tp) {
					t.Fatalf("step %d: tracker notified non-true predicate %v", step, tp)
				}
			}

		case op < 85 && len(snapshots) < 8:
			snapshots = append(snapshots, cloneOracle(oracle))
			a.NewDecisionLevel()

		default:
			if len(snapshots) == 0 {
				continue
			}
			target := rng.Intn(len(snapshots))
			a.BacktrackTo(target)
			oracle = snapshots[target]
			snapshots = snapshots[:target]
		}

		// Verify domains, hole-skipping boundary invariant, Eval/Not duality, and level snapshots.
		for i := 0; i < numVars; i++ {
			x := DomainID(i)
			lb, ub := a.LowerBound(x), a.UpperBound(x)
			if lb > ub || !a.Contains(x, lb) || !a.Contains(x, ub) {
				t.Fatalf("step %d var %d: boundary invariant broken [%d, %d]", step, i, lb, ub)
			}
			for v := loVal - 1; v <= hiVal+1; v++ {
				want := oracle[i].vals[v]
				if got := a.Contains(x, v); got != want {
					t.Fatalf("step %d var %d val %d: Contains=%v, want %v", step, i, v, got, want)
				}
				for _, p := range []Predicate{PredLowerBound(x, v), PredUpperBound(x, v), PredEqual(x, v), PredNotEqual(x, v)} {
					ev := a.Eval(p)
					if a.IsTrue(p) != (ev == TruthTrue) || a.IsFalse(p) != (ev == TruthFalse) || a.IsUnknown(p) != (ev == TruthUnknown) {
						t.Fatalf("step %d: IsTrue/IsFalse/IsUnknown(%v) = (%v,%v,%v), want Eval=%v",
							step, p, a.IsTrue(p), a.IsFalse(p), a.IsUnknown(p), ev)
					}
					if a.Eval(p.Not()) != ev.Not() {
						t.Fatalf("step %d: Eval(%v)=%v != Eval(%v).Not()", step, p, ev, p.Not())
					}
					_, _, infoOK := a.UpdateInfo(p)
					if infoOK != (ev == TruthTrue) {
						t.Fatalf("step %d: UpdateInfo(%v) ok=%v, want %v", step, p, infoOK, ev == TruthTrue)
					}
				}
			}

			// Verify LowerBoundAtLevel / UpperBoundAtLevel / ContainsAtLevel match saved snapshots.
			for dl, snap := range snapshots {
				snapLB, snapUB := hiVal+1, loVal-1
				for v := range snap[i].vals {
					if v < snapLB {
						snapLB = v
					}
					if v > snapUB {
						snapUB = v
					}
				}
				if got := a.LowerBoundAtLevel(x, int32(dl)); got != snapLB {
					t.Fatalf("step %d var %d dl %d: LowerBoundAtLevel=%d, want %d", step, i, dl, got, snapLB)
				}
				if got := a.UpperBoundAtLevel(x, int32(dl)); got != snapUB {
					t.Fatalf("step %d var %d dl %d: UpperBoundAtLevel=%d, want %d", step, i, dl, got, snapUB)
				}
				for v := loVal; v <= hiVal; v++ {
					if got := a.ContainsAtLevel(x, v, int32(dl)); got != snap[i].vals[v] {
						t.Fatalf("step %d var %d dl %d val %d: ContainsAtLevel=%v, want %v", step, i, dl, v, got, snap[i].vals[v])
					}
				}
			}
		}

		// Verify trail implication graph acyclicity for every eager reason on the trail.
		for pos := 0; pos < a.TrailLen(); pos++ {
			e := a.TrailEntryAt(pos)
			if e.Reason == NoReason || e.Reason.IsNogood() {
				continue
			}
			for _, rp := range a.Reasons().Slice(e.Reason) {
				_, rPos, ok := a.UpdateInfo(rp)
				if !ok || int(rPos) >= pos {
					t.Fatalf("step %d trail[%d] (%v): eager reason %v has ok=%v rPos=%d (must be < %d)",
						step, pos, e.Pred, rp, ok, rPos, pos)
				}
			}
		}
	}

	for _, sp := range []Predicate{TruePredicate, FalsePredicate, NoPredicate, NewPredicate(NoDomain, PredLE, 7)} {
		ev := a.Eval(sp)
		if a.IsTrue(sp) != (ev == TruthTrue) || a.IsFalse(sp) != (ev == TruthFalse) || a.IsUnknown(sp) != (ev == TruthUnknown) {
			t.Fatalf("sentinel %v: IsTrue/IsFalse/IsUnknown=(%v,%v,%v), want Eval=%v",
				sp, a.IsTrue(sp), a.IsFalse(sp), a.IsUnknown(sp), ev)
		}
	}
}

func TestAssignmentsUpdateInfoExhaustiveStacks(t *testing.T) {
	// Verify GE and LE UpdateInfo across every update stack length 0..40,
	// including init bounds, out-of-range false queries, exact thresholds,
	// interior lifted values, and extreme int32 domain values (testing sign-diff
	// overflow safety in the branchless binary search).
	a := NewAssignments()
	const loInit int32 = math.MinInt32 + 10
	const hiInit int32 = math.MaxInt32 - 10
	x := a.NewDomain(0, 200)
	ext := a.NewDomain(loInit, hiInit)

	refGE := func(ups []boundUpdate, initLB, v int32) (int32, int32, bool) {
		if v <= initLB {
			return 0, -1, true
		}
		for _, u := range ups {
			if u.val >= v {
				return u.level, u.trailPos, true
			}
		}
		return 0, 0, false
	}
	refLE := func(ups []boundUpdate, initUB, v int32) (int32, int32, bool) {
		if v >= initUB {
			return 0, -1, true
		}
		for _, u := range ups {
			if u.val <= v {
				return u.level, u.trailPos, true
			}
		}
		return 0, 0, false
	}

	for n := 0; n <= 40; n++ {
		if n > 0 {
			a.NewDecisionLevel()
			if ok, _ := a.PostDecision(PredLowerBound(x, int32(n*3))); !ok {
				t.Fatalf("step %d: Post GE failed", n)
			}
			if ok, _ := a.Post(PredUpperBound(x, int32(200-n*2)), NoReason); !ok {
				t.Fatalf("step %d: Post LE failed", n)
			}
		}
		lbUps := a.lbUpdates[x]
		ubUps := a.ubUpdates[x]
		for v := int32(-2); v <= 202; v++ {
			gotDL, gotPos, gotOK := a.UpdateInfo(PredLowerBound(x, v))
			wantDL, wantPos, wantOK := refGE(lbUps, 0, v)
			if gotDL != wantDL || gotPos != wantPos || gotOK != wantOK {
				t.Fatalf("n=%d GE(%d) = (%d,%d,%v), want (%d,%d,%v)", n, v, gotDL, gotPos, gotOK, wantDL, wantPos, wantOK)
			}
			gotDL, gotPos, gotOK = a.UpdateInfo(PredUpperBound(x, v))
			wantDL, wantPos, wantOK = refLE(ubUps, 200, v)
			if gotDL != wantDL || gotPos != wantPos || gotOK != wantOK {
				t.Fatalf("n=%d LE(%d) = (%d,%d,%v), want (%d,%d,%v)", n, v, gotDL, gotPos, gotOK, wantDL, wantPos, wantOK)
			}
		}
	}

	// Overflow check for branchless int64 subtraction across full int32 span.
	for i := int32(1); i <= 20; i++ {
		a.NewDecisionLevel()
		lb := loInit + i*100_000_000
		ub := hiInit - i*100_000_000
		if ok, _ := a.PostDecision(PredLowerBound(ext, lb)); !ok {
			t.Fatalf("ext step %d GE failed", i)
		}
		if ok, _ := a.Post(PredUpperBound(ext, ub), NoReason); !ok {
			t.Fatalf("ext step %d LE failed", i)
		}
	}
	extLBUps := a.lbUpdates[ext]
	extUBUps := a.ubUpdates[ext]
	for _, v := range []int32{loInit, loInit + 1, -1_000_000_000, -1, 0, 1, 1_000_000_000, hiInit - 1, hiInit} {
		gotDL, gotPos, gotOK := a.UpdateInfo(PredLowerBound(ext, v))
		wantDL, wantPos, wantOK := refGE(extLBUps, loInit, v)
		if gotDL != wantDL || gotPos != wantPos || gotOK != wantOK {
			t.Fatalf("ext GE(%d) = (%d,%d,%v), want (%d,%d,%v)", v, gotDL, gotPos, gotOK, wantDL, wantPos, wantOK)
		}
		gotDL, gotPos, gotOK = a.UpdateInfo(PredUpperBound(ext, v))
		wantDL, wantPos, wantOK = refLE(extUBUps, hiInit, v)
		if gotDL != wantDL || gotPos != wantPos || gotOK != wantOK {
			t.Fatalf("ext LE(%d) = (%d,%d,%v), want (%d,%d,%v)", v, gotDL, gotPos, gotOK, wantDL, wantPos, wantOK)
		}
	}
}

func TestAssignmentsUnitAndOffsetAffineViews(t *testing.T) {
	a := NewAssignments()
	x := a.NewDomain(-5, 10)
	id := NewIntVar(x)
	off := NewIntVar(x).OffsetBy(-3)
	neg := NewIntVar(x).Negate().OffsetBy(4)
	c := ConstVar(9)

	if a.VarLowerBound(id) != -5 || a.VarUpperBound(id) != 10 || a.VarInitLowerBound(id) != -5 || a.VarInitUpperBound(id) != 10 {
		t.Fatalf("identity bounds mismatch")
	}
	if a.VarLowerBound(off) != -8 || a.VarUpperBound(off) != 7 || a.VarInitLowerBound(off) != -8 || a.VarInitUpperBound(off) != 7 {
		t.Fatalf("offset bounds mismatch")
	}
	if a.VarLowerBound(neg) != -6 || a.VarUpperBound(neg) != 9 || a.VarInitLowerBound(neg) != -6 || a.VarInitUpperBound(neg) != 9 {
		t.Fatalf("negated offset bounds mismatch")
	}
	if a.VarLowerBound(c) != 9 || a.VarUpperBound(c) != 9 || a.VarInitLowerBound(c) != 9 || a.VarInitUpperBound(c) != 9 {
		t.Fatalf("const bounds mismatch")
	}
	if ok, _ := a.Post(PredEqual(x, 2), NoReason); !ok {
		t.Fatal("Post EQ failed")
	}
	if a.VarValue(id) != 2 || a.VarValue(off) != -1 || a.VarValue(neg) != 2 || a.VarValue(c) != 9 {
		t.Fatalf("VarValue mismatch: id=%d off=%d neg=%d c=%d", a.VarValue(id), a.VarValue(off), a.VarValue(neg), a.VarValue(c))
	}
}

func BenchmarkAssignmentsUpdateInfo(b *testing.B) {
	for _, stackLen := range []int{1, 4, 8, 16, 24, 32, 64, 128} {
		a := NewAssignments()
		x := a.NewDomain(0, int32(stackLen*4+10))
		for i := 1; i <= stackLen; i++ {
			a.NewDecisionLevel()
			_, _ = a.PostDecision(PredLowerBound(x, int32(i*3)))
		}
		rng := rand.New(rand.NewSource(7))
		queries := make([]Predicate, 1024)
		for i := range queries {
			v := int32(rng.Intn(stackLen*3 + 1))
			queries[i] = PredLowerBound(x, v)
		}
		b.Run("len="+itoaBench(stackLen), func(b *testing.B) {
			var sink int32
			for i := 0; i < b.N; i++ {
				dl, pos, _ := a.UpdateInfo(queries[i&1023])
				sink += dl + pos
			}
			_ = sink
		})
	}
}

func itoaBench(n int) string {
	if n == 0 {
		return "0"
	}
	var buf [12]byte
	i := len(buf)
	for n > 0 {
		i--
		buf[i] = byte('0' + n%10)
		n /= 10
	}
	return string(buf[i:])
}
