package engine

import "testing"

func TestNogoodPropagatorUnitAndConflict(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)

	x := a.NewDomain(0, 10)
	y := a.NewDomain(0, 10)
	z := a.NewDomain(0, 10)

	// [x >= 5] ∧ [y <= 3] ∧ [z >= 4] -> ⊥
	if !np.AddPermanent(a, []Predicate{
		PredLowerBound(x, 5),
		PredUpperBound(y, 3),
		PredLowerBound(z, 4),
	}) {
		t.Fatal("AddPermanent unexpectedly failed")
	}

	// Decide [x >= 6] (entails [x >= 5]): still 2 unknown predicates, no propagation.
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(x, 6))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict at DL 1")
	}
	if a.UpperBound(z) != 10 {
		t.Fatalf("z should not be tightened yet, got UB=%d", a.UpperBound(z))
	}

	// Decide [y <= 2] (entails [y <= 3]): must unit-propagate [z <= 3]!
	a.NewDecisionLevel()
	a.PostDecision(PredUpperBound(y, 2))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict at DL 2")
	}
	if a.UpperBound(z) != 3 {
		t.Fatalf("expected UB(z) = 3 after unit nogood propagation, got %d", a.UpperBound(z))
	}

	// Verify zero-copy NogoodReason expands to {[x >= 5], [y <= 3]}.
	last := a.TrailEntryAt(a.TrailLen() - 1)
	if !last.Reason.IsNogood() {
		t.Fatalf("expected zero-copy NogoodReason, got %v", last.Reason)
	}
	reason := np.ResolveReason(last.Reason, nil)
	if len(reason) != 2 {
		t.Fatalf("expected 2 predicates in resolved reason, got %v", reason)
	}
	for _, rp := range reason {
		if !a.IsTrue(rp) {
			t.Fatalf("reason predicate %s is not true on trail", rp)
		}
	}

	// Backtrack to DL 0, then force all three predicates true to trigger conflict.
	a.BacktrackTo(0)
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(x, 5))
	a.PostDecision(PredUpperBound(y, 3))
	a.PostDecision(PredLowerBound(z, 4))
	conflict, ok := np.Propagate(a)
	if ok {
		t.Fatal("expected conflict when all predicates are true")
	}
	if len(conflict) != 3 {
		t.Fatalf("expected 3-predicate conflict, got %v", conflict)
	}
	for _, cp := range conflict {
		if !a.IsTrue(cp) {
			t.Fatalf("conflict predicate %s is not true on trail", cp)
		}
	}
}

func TestNogoodPropagatorExtendedWithoutExclusions(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)

	x := a.NewDomain(0, 20)
	y := a.NewDomain(0, 1)

	// [y >= 1] ∧ [x >= 5] ∧ [x <= 10] -> ⊥ (forbids x ∈ [5, 10] when y == 1).
	if !np.AddPermanent(a, []Predicate{
		PredLowerBound(x, 5),
		PredUpperBound(x, 10),
		PredLowerBound(y, 1),
	}) {
		t.Fatal("AddPermanent failed")
	}

	// Case 1: lb(x) >= 5, then y = 1 -> must tighten LB(x) to 11.
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(x, 6))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict")
	}
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(y, 1))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict")
	}
	if a.LowerBound(x) != 11 {
		t.Fatalf("expected LB(x) = 11, got %d", a.LowerBound(x))
	}

	// Case 2: backtrack, ub(x) <= 10, then y = 1 -> must tighten UB(x) to 4.
	a.BacktrackTo(0)
	a.NewDecisionLevel()
	a.PostDecision(PredUpperBound(x, 9))
	a.PostDecision(PredLowerBound(y, 1))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict")
	}
	if a.UpperBound(x) != 4 {
		t.Fatalf("expected UB(x) = 4, got %d", a.UpperBound(x))
	}

	// Case 3: backtrack, x ∈ [0, 20], y = 1 -> small interior range [5, 10] punches holes 5..10.
	a.BacktrackTo(0)
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(y, 1))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict")
	}
	for v := int32(5); v <= 10; v++ {
		if a.Contains(x, v) {
			t.Fatalf("expected interior hole at x=%d", v)
		}
	}
	if !a.Contains(x, 4) || !a.Contains(x, 11) {
		t.Fatal("boundary values 4 and 11 should remain in domain")
	}
}

func TestNogoodPropagatorExtendedWideInteriorWatchMigration(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)

	x := a.NewDomain(0, 500)
	y := a.NewDomain(0, 1)

	// Wide interior forbidden range [100, 300] (> 64): no holes punched when x ∈ [0, 500].
	if !np.AddPermanent(a, []Predicate{
		PredLowerBound(x, 100),
		PredUpperBound(x, 300),
		PredLowerBound(y, 1),
	}) {
		t.Fatal("AddPermanent failed")
	}

	// Set y = 1 at DL 1: cannot prune x yet, MUST migrate watch onto both x predicates!
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(y, 1))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict at DL 1")
	}
	if a.LowerBound(x) != 0 || a.UpperBound(x) != 500 {
		t.Fatalf("x bounds should stay [0, 500], got [%d, %d]", a.LowerBound(x), a.UpperBound(x))
	}

	// At DL 2, push LB(x) >= 120 -> MUST wake up and jump LB(x) to 301!
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(x, 120))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict at DL 2")
	}
	if a.LowerBound(x) != 301 {
		t.Fatalf("expected LB(x) = 301 after migrated watch woke up, got %d", a.LowerBound(x))
	}

	// Backtrack to DL 1 and push UB(x) <= 250 -> MUST jump UB(x) to 99!
	a.BacktrackTo(1)
	a.NewDecisionLevel()
	a.PostDecision(PredUpperBound(x, 250))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict on upper bound")
	}
	if a.UpperBound(x) != 99 {
		t.Fatalf("expected UB(x) = 99 after migrated watch woke up, got %d", a.UpperBound(x))
	}
}

func TestNogoodPropagatorExtendedWithExclusions(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)

	x := a.NewDomain(0, 200)
	y := a.NewDomain(0, 1)

	// [y >= 1] ∧ [x >= 10] ∧ [x <= 150] ∧ [x != 40] ∧ [x != 120] -> ⊥
	// Under y == 1, forbidden values are [10, 150] \ {40, 120}.
	if !np.AddPermanent(a, []Predicate{
		PredLowerBound(x, 10),
		PredUpperBound(x, 150),
		PredNotEqual(x, 40),
		PredNotEqual(x, 120),
		PredLowerBound(y, 1),
	}) {
		t.Fatal("AddPermanent failed")
	}

	// Case 1: x ∈ [10, 200], y = 1 -> lower-end tightening jumps LB to 40.
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(x, 10))
	a.PostDecision(PredLowerBound(y, 1))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict")
	}
	if a.LowerBound(x) != 40 {
		t.Fatalf("expected LB(x) = 40, got %d", a.LowerBound(x))
	}

	// Now remove 40 at DL 2 -> LB jumps to 41, loop continues to 120!
	a.NewDecisionLevel()
	a.PostDecision(PredNotEqual(x, 40))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict removing 40")
	}
	if a.LowerBound(x) != 120 {
		t.Fatalf("expected LB(x) = 120 after removing 40, got %d", a.LowerBound(x))
	}

	// Case 2: backtrack, x ∈ [0, 150], y = 1 -> upper-end tightening retreats UB to 120.
	a.BacktrackTo(0)
	a.NewDecisionLevel()
	a.PostDecision(PredUpperBound(x, 150))
	a.PostDecision(PredLowerBound(y, 1))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict")
	}
	if a.UpperBound(x) != 120 {
		t.Fatalf("expected UB(x) = 120, got %d", a.UpperBound(x))
	}

	// Case 3: backtrack, x ∈ [10, 150] with holes at 40 and 120 already -> CONFLICT!
	a.BacktrackTo(0)
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(x, 10))
	a.PostDecision(PredUpperBound(x, 150))
	a.PostDecision(PredNotEqual(x, 40))
	a.PostDecision(PredNotEqual(x, 120))
	a.PostDecision(PredLowerBound(y, 1))
	conflict, ok := np.Propagate(a)
	if ok {
		t.Fatal("expected conflict when entire domain is forbidden")
	}
	for _, p := range conflict {
		if !a.IsTrue(p) {
			t.Fatalf("conflict predicate %s is not true on trail", p)
		}
	}
}

func TestNogoodPropagatorReduceDBAndSimplifyAtRoot(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.95)

	vars := make([]DomainID, 6)
	for i := range vars {
		vars[i] = a.NewDomain(0, 5)
	}

	// Add 10 local learned nogoods (LBD = 6, len = 3) and 2 core nogoods (LBD = 3).
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(vars[1], 1))
	a.PostDecision(PredLowerBound(vars[2], 1))

	for i := 0; i < 10; i++ {
		preds := []Predicate{
			PredLowerBound(vars[0], int32(i%4+1)),
			PredLowerBound(vars[1], 1),
			PredLowerBound(vars[3], int32(i%4+1)),
		}
		// Ensure preds[0] is unknown before AddLearned.
		a.BacktrackTo(1)
		ngID, ok := np.AddLearned(a, preds, 6)
		if !ok {
			t.Fatalf("AddLearned %d failed", i)
		}
		if i >= 5 {
			// Give later nogoods higher activity so earlier ones are deleted first.
			np.DecayActivities()
			np.bumpNogood(&np.nogoods[ngID])
		}
		a.BacktrackTo(0)
		a.NewDecisionLevel()
		a.PostDecision(PredLowerBound(vars[1], 1))
	}

	// Add 1 nogood with LBD = 4 (goes directly to cores).
	_, ok := np.AddLearned(a, []Predicate{
		PredLowerBound(vars[4], 2),
		PredLowerBound(vars[1], 1),
		PredLowerBound(vars[5], 2),
	}, 4)
	if !ok {
		t.Fatal("core AddLearned failed")
	}

	if np.NumCores() != 1 {
		t.Fatalf("expected 1 core nogood, got %d", np.NumCores())
	}
	beforeLearned := np.NumLearned()

	np.ReduceDB(a)
	if np.NumLearned() >= beforeLearned {
		t.Fatalf("ReduceDB should delete unlocked locals: before=%d after=%d", beforeLearned, np.NumLearned())
	}
	if np.RemovedCount() == 0 {
		t.Fatal("expected RemovedCount > 0 after ReduceDB")
	}
	if np.NumCores() != 1 {
		t.Fatalf("core nogoods must not be deleted by ReduceDB, got %d", np.NumCores())
	}

	// Test SimplifyAtRoot: post root fact satisfying a permanent nogood and compacting another.
	a.BacktrackTo(0)
	if !np.AddPermanent(a, []Predicate{
		PredLowerBound(vars[0], 3),
		PredLowerBound(vars[1], 3),
		PredLowerBound(vars[2], 2),
	}) {
		t.Fatal("AddPermanent failed")
	}
	a.Post(PredLowerBound(vars[2], 2), NoReason) // root-TRUE -> compacted out of preds[2:]
	np.SimplifyAtRoot(a)
	if len(np.permanent) != 1 || len(np.predsOf(&np.nogoods[np.permanent[0]])) != 2 {
		t.Fatalf("expected root-true predicate compacted out, got %v", np.predsOf(&np.nogoods[np.permanent[0]]))
	}

	a.Post(PredUpperBound(vars[0], 2), NoReason) // falsifies [x0 >= 3] -> satisfies nogood
	np.SimplifyAtRoot(a)
	if len(np.permanent) != 0 {
		t.Fatalf("expected root-satisfied nogood removed, got %d remaining", len(np.permanent))
	}
}

func assertArenaLiveExact(t *testing.T, np *NogoodPropagator) {
	t.Helper()
	want := 0
	var prevEnd uint32
	for i := range np.nogoods {
		ng := &np.nogoods[i]
		if ng.deleted {
			continue
		}
		if ng.predOff < prevEnd {
			t.Fatalf("nogood %d predOff=%d overlaps or precedes prevEnd=%d", i, ng.predOff, prevEnd)
		}
		prevEnd = ng.predOff + ng.predLen
		if int(prevEnd) > len(np.predArena) {
			t.Fatalf("nogood %d span [%d:%d] exceeds predArena len=%d", i, ng.predOff, prevEnd, len(np.predArena))
		}
		want += int(ng.predLen)
	}
	if np.arenaLive != want {
		t.Fatalf("arenaLive mismatch: got %d, want %d", np.arenaLive, want)
	}
}

func TestNogoodPropagatorPredArenaInPlaceCompactionAndReasonStability(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.95)

	vars := make([]DomainID, 40)
	for i := range vars {
		vars[i] = a.NewDomain(0, 10)
	}

	// Install a core nogood whose zero-copy NogoodReason stays locked on the trail
	// across multiple arena growths and in-place ReduceDB compactions.
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(vars[0], 5))
	a.PostDecision(PredLowerBound(vars[1], 5))
	coreID, ok := np.AddLearned(a, []Predicate{
		PredLowerBound(vars[2], 5),
		PredLowerBound(vars[0], 5),
		PredLowerBound(vars[1], 5),
	}, 3)
	if !ok {
		t.Fatal("core AddLearned failed")
	}
	if a.UpperBound(vars[2]) != 4 {
		t.Fatalf("expected unit propagation UB(v2)=4, got %d", a.UpperBound(vars[2]))
	}
	lockedPos := a.TrailLen() - 1
	lockedRef := a.TrailEntryAt(lockedPos).Reason
	if !lockedRef.IsNogood() || lockedRef.NogoodID() != coreID {
		t.Fatalf("expected locked NogoodReason(%d), got %v", coreID, lockedRef)
	}
	wantReason := append([]Predicate(nil), np.ResolveReason(lockedRef, nil)...)

	// Add enough local nogoods (LBD=6, len=16) to exceed minPredArenaCompact (8192).
	preds := make([]Predicate, 16)
	for i := 0; i < 600; i++ {
		for j := range preds {
			preds[j] = PredLowerBound(vars[3+(i+j)%37], int32(i%4+1))
		}
		if _, ok := np.AddLearned(a, preds, 6); !ok {
			t.Fatalf("AddLearned %d failed", i)
		}
		if i == 300 {
			np.DecayActivities()
		}
	}
	assertArenaLiveExact(t, np)
	beforeLen := len(np.predArena)
	beforeCap := cap(np.predArena)
	if beforeLen < minPredArenaCompact {
		t.Fatalf("expected predArena len >= %d before compaction, got %d", minPredArenaCompact, beforeLen)
	}

	// Repeatedly reduce DB until dead ratio triggers in-place compaction.
	compacted := false
	for round := 0; round < 4; round++ {
		np.ReduceDB(a)
		assertArenaLiveExact(t, np)
		if !compacted && len(np.predArena) < beforeLen {
			compacted = true
			if len(np.predArena) != np.arenaLive {
				t.Fatalf("round %d: expected compacted predArena len=%d to equal live=%d", round, len(np.predArena), np.arenaLive)
			}
		}
	}
	if !compacted {
		t.Fatalf("expected predArena compaction after ReduceDB: len=%d beforeLen=%d live=%d", len(np.predArena), beforeLen, np.arenaLive)
	}
	if cap(np.predArena) != beforeCap {
		t.Fatalf("expected in-place compaction to preserve cap=%d, got %d", beforeCap, cap(np.predArena))
	}

	// Verify locked core nogood ID and ResolveReason are completely unchanged.
	gotReason := np.ResolveReason(lockedRef, nil)
	if len(gotReason) != len(wantReason) {
		t.Fatalf("resolved reason len changed after compaction: got %v, want %v", gotReason, wantReason)
	}
	for i := range wantReason {
		if gotReason[i] != wantReason[i] {
			t.Fatalf("resolved reason[%d] changed: got %s, want %s", i, gotReason[i], wantReason[i])
		}
	}

	// Trigger discardNewNogood on an immediate conflict and ensure predArena rewinds cleanly.
	cA := a.NewDomain(0, 10)
	cB := a.NewDomain(0, 10)
	a.NewDecisionLevel()
	if ok, _ := a.PostDecision(PredLowerBound(cA, 8)); !ok {
		t.Fatal("PostDecision cA failed")
	}
	if ok, _ := a.PostDecision(PredLowerBound(cB, 8)); !ok {
		t.Fatal("PostDecision cB failed")
	}
	lenBeforeDiscard := len(np.predArena)
	if _, ok := np.AddLearned(a, []Predicate{
		PredLowerBound(cA, 8),
		PredLowerBound(cB, 8),
	}, 2); ok {
		t.Fatal("expected immediate conflict from AddLearned")
	}
	if len(np.predArena) != lenBeforeDiscard {
		t.Fatalf("expected predArena rewound to %d after discard, got %d", lenBeforeDiscard, len(np.predArena))
	}
	assertArenaLiveExact(t, np)
}

func TestNogoodPropagatorSimplifyAtRootCompactsArena(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.95)

	vars := make([]DomainID, 32)
	for i := range vars {
		vars[i] = a.NewDomain(0, 10)
	}

	// Create 500 permanent nogoods of length 20 (10,000 > minPredArenaCompact).
	// Even nogoods contain vars[0] >= 5 (root-satisfied later); odd ones contain
	// vars[1] >= 5 (root-true later and shortened in place).
	for i := 0; i < 500; i++ {
		preds := make([]Predicate, 20)
		preds[0] = PredLowerBound(vars[2+i%30], 5)
		preds[1] = PredLowerBound(vars[2+(i+1)%30], 5)
		if i%2 == 0 {
			preds[2] = PredLowerBound(vars[0], 5)
		} else {
			preds[2] = PredLowerBound(vars[1], 5)
		}
		for j := 3; j < len(preds); j++ {
			preds[j] = PredLowerBound(vars[2+(i+j-1)%30], 1)
		}
		if !np.AddPermanent(a, preds) {
			t.Fatalf("AddPermanent %d failed", i)
		}
	}
	assertArenaLiveExact(t, np)
	beforeCap := cap(np.predArena)

	a.Post(PredUpperBound(vars[0], 4), NoReason)
	a.Post(PredLowerBound(vars[1], 5), NoReason)
	np.SimplifyAtRoot(a)
	assertArenaLiveExact(t, np)
	if len(np.predArena) != np.arenaLive {
		t.Fatalf("expected compacted predArena after SimplifyAtRoot: len=%d live=%d", len(np.predArena), np.arenaLive)
	}
	if cap(np.predArena) != beforeCap {
		t.Fatalf("expected in-place compaction to preserve cap=%d, got %d", beforeCap, cap(np.predArena))
	}
	if len(np.permanent) != 250 {
		t.Fatalf("expected 250 surviving permanent nogoods, got %d", len(np.permanent))
	}
	for _, ngID := range np.permanent {
		if ng := &np.nogoods[ngID]; ng.predLen != 19 {
			t.Fatalf("expected surviving nogood %d compacted to len 19, got %d", ngID, ng.predLen)
		}
	}
}

func TestNogoodPropagatorSplitWatchesSurviveReduceDB(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.95)

	const numVars = 128
	vars := make([]DomainID, numVars)
	for i := range vars {
		vars[i] = a.NewDomain(0, 10)
	}

	a.NewDecisionLevel()
	for i := 0; i < 1600; i++ {
		v0 := vars[i%numVars]
		v1 := vars[(i*3+1)%numVars]
		v2 := vars[(i*7+2)%numVars]
		if _, ok := np.AddLearned(a, []Predicate{
			PredLowerBound(v0, int32(i%5+1)),
			PredLowerBound(v1, int32(i%5+1)),
			PredLowerBound(v2, int32(i%5+1)),
		}, 6); !ok {
			t.Fatalf("AddLearned %d failed", i)
		}
	}

	pA := a.NewDomain(0, 10)
	pB := a.NewDomain(0, 10)
	if !np.AddPermanent(a, []Predicate{
		PredLowerBound(pA, 6),
		PredLowerBound(pB, 6),
	}) {
		t.Fatal("AddPermanent failed")
	}

	for round := 0; round < 5; round++ {
		np.ReduceDB(a)
	}
	for pid, wl := range np.watches {
		if len(wl.guards) != len(wl.ngIDs) {
			t.Fatalf("watch %d length mismatch: guards=%d ngIDs=%d", pid, len(wl.guards), len(wl.ngIDs))
		}
	}

	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(pA, 6))
	if _, ok := np.Propagate(a); !ok {
		t.Fatal("unexpected conflict before pB >= 6")
	}
	if a.UpperBound(pB) != 5 {
		t.Fatalf("expected UB(pB)=5 after ReduceDB, got %d", a.UpperBound(pB))
	}
	a.BacktrackTo(1)
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(pA, 6))
	a.PostDecision(PredLowerBound(pB, 6))
	if _, ok := np.Propagate(a); ok {
		t.Fatal("expected conflict from surviving permanent nogood after ReduceDB")
	}
}

func TestNogoodPropagatorResolveReasonSkipPositions(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.95)
	vars := make([]DomainID, 4)
	preds := make([]Predicate, 4)
	for i := range vars {
		vars[i] = a.NewDomain(0, 10)
		preds[i] = PredLowerBound(vars[i], 5)
	}
	a.NewDecisionLevel()
	ngID, ok := np.AddLearned(a, preds, 3)
	if !ok {
		t.Fatal("AddLearned failed")
	}
	stored := np.predsOf(&np.nogoods[ngID])
	for skip := 0; skip <= len(stored); skip++ {
		var want []Predicate
		for i, p := range stored {
			if i != skip {
				want = append(want, p)
			}
		}
		got := np.ResolveReason(NogoodReason(ngID, uint32(skip)), nil)
		if len(got) != len(want) {
			t.Fatalf("skip=%d: got %v, want %v", skip, got, want)
		}
		for i := range want {
			if got[i] != want[i] {
				t.Fatalf("skip=%d idx=%d: got %s, want %s", skip, i, got[i], want[i])
			}
		}
	}
}

func BenchmarkNogoodAddLearnedAndReduceDB(b *testing.B) {
	const numVars = 64
	const batchSize = 2000
	a := NewAssignments()
	vars := make([]DomainID, numVars)
	for i := range vars {
		vars[i] = a.NewDomain(0, 100)
	}
	preds := make([]Predicate, 12)
	b.ReportAllocs()
	b.ResetTimer()
	for iter := 0; iter < b.N; iter++ {
		np := NewNogoodPropagator(0.999)
		a.BacktrackTo(0)
		a.NewDecisionLevel()
		for i := 0; i < batchSize; i++ {
			for j := range preds {
				d := vars[(i*7+j*13)%numVars]
				preds[j] = PredLowerBound(d, int32((i+j*5)%80+1))
			}
			if _, ok := np.AddLearned(a, preds, uint32(i%8+3)); !ok {
				b.Fatal("AddLearned unexpectedly failed")
			}
			if (i+1)%500 == 0 {
				np.DecayActivities()
				np.ReduceDB(a)
			}
		}
	}
}

func BenchmarkNogoodPropagateWatchList(b *testing.B) {
	const numVars = 128
	const numNogoods = 2048
	a := NewAssignments()
	vars := make([]DomainID, numVars)
	for i := range vars {
		vars[i] = a.NewDomain(0, 10)
	}
	np := NewNogoodPropagator(0.999)
	trigger := vars[0]
	for i := 0; i < numNogoods; i++ {
		guard := vars[1+(i%(numVars-2))]
		other := vars[1+((i+17)%(numVars-2))]
		if other == guard {
			other = vars[numVars-1]
		}
		if !np.AddPermanent(a, []Predicate{
			PredLowerBound(trigger, 5),
			PredLowerBound(guard, 5),
			PredLowerBound(other, 5),
		}) {
			b.Fatal("AddPermanent failed")
		}
	}
	// Falsify half the guards so the watch scan hits both the inline guard fast path
	// and watch replacement / active checks.
	a.NewDecisionLevel()
	for i := 1; i < numVars-1; i += 2 {
		a.PostDecision(PredUpperBound(vars[i], 4))
	}
	b.ReportAllocs()
	b.ResetTimer()
	for iter := 0; iter < b.N; iter++ {
		a.NewDecisionLevel()
		a.PostDecision(PredLowerBound(trigger, 5))
		if _, ok := np.Propagate(a); !ok {
			b.Fatal("unexpected conflict")
		}
		a.BacktrackTo(1)
	}
}

func BenchmarkNogoodResolveReason(b *testing.B) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)
	vars := make([]DomainID, 16)
	for i := range vars {
		vars[i] = a.NewDomain(0, 10)
	}
	preds := make([]Predicate, len(vars))
	for i, d := range vars {
		preds[i] = PredLowerBound(d, 5)
	}
	a.NewDecisionLevel()
	for i := 1; i < len(vars); i++ {
		a.PostDecision(preds[i])
	}
	ngID, ok := np.AddLearned(a, preds, 4)
	if !ok {
		b.Fatal("AddLearned failed")
	}
	ref := NogoodReason(ngID, 0)
	dst := make([]Predicate, 0, 32)
	b.ReportAllocs()
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		dst = np.ResolveReason(ref, dst[:0])
	}
	if len(dst) != len(vars)-1 {
		b.Fatalf("unexpected len %d", len(dst))
	}
}
