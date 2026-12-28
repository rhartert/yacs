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
	if len(np.permanent) != 1 || len(np.nogoods[np.permanent[0]].preds) != 2 {
		t.Fatalf("expected root-true predicate compacted out, got %v", np.nogoods[np.permanent[0]].preds)
	}

	a.Post(PredUpperBound(vars[0], 2), NoReason) // falsifies [x0 >= 3] -> satisfies nogood
	np.SimplifyAtRoot(a)
	if len(np.permanent) != 0 {
		t.Fatalf("expected root-satisfied nogood removed, got %d remaining", len(np.permanent))
	}
}
