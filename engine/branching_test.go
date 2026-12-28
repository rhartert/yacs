package engine

import "testing"

func TestVSIDSBrancherActivityAndValueSaving(t *testing.T) {
	a := NewAssignments()
	x := a.NewDomain(0, 10)
	y := a.NewDomain(0, 10)
	z := a.NewDomain(0, 1)

	b := NewVSIDSBrancher(0.95, true)
	b.OnNewVar(x)
	b.OnNewVar(y)
	b.OnNewVar(z)

	// Bump y so it becomes highest activity.
	b.OnConflictVar(y)
	p, ok := b.NextDecision(a)
	if !ok || p != PredUpperBound(y, 0) {
		t.Fatalf("expected [y <= 0], got (%s, %v)", p, ok)
	}

	// Simulate assigning y = 7 then backtracking with saved value 7.
	a.NewDecisionLevel()
	a.PostDecision(PredEqual(y, 7))
	// Next decision should skip assigned y and pick x (tie broken by smaller ID).
	p, ok = b.NextDecision(a)
	if !ok || p.Domain() != x {
		t.Fatalf("expected x when y is assigned, got (%s, %v)", p, ok)
	}

	// Backtrack y and notify brancher of saved value 7.
	a.BacktrackTo(0)
	b.OnBacktrack(y, 7)

	// y is back in heap with highest activity and saved value 7 (interior of [0, 10]).
	p, ok = b.NextDecision(a)
	if !ok || p != PredUpperBound(y, 7) {
		t.Fatalf("expected saved-value split [y <= 7], got (%s, %v)", p, ok)
	}
	// Apply [y <= 7]: y is now [0, 7], still unassigned! Next decision should try [y >= 7] (since sv == ub).
	a.NewDecisionLevel()
	a.PostDecision(p)
	p, ok = b.NextDecision(a)
	if !ok || p != PredLowerBound(y, 7) {
		t.Fatalf("expected [y >= 7] when savedVal == ub, got (%s, %v)", p, ok)
	}

	// Boolean saved value 1 -> [z >= 1]; saved value 0 -> [z <= 0].
	b.OnDecay()
	b.OnConflictVar(z)
	b.OnConflictVar(z)
	b.OnBacktrack(z, 1)
	p, ok = b.NextDecision(a)
	if !ok || p != PredLowerBound(z, 1) {
		t.Fatalf("expected [z >= 1] for bool saved=1, got (%s, %v)", p, ok)
	}
}

func TestStaticBranchersAndAlternating(t *testing.T) {
	a := NewAssignments()
	x := NewIntVar(a.NewDomain(5, 15)) // size 11, lb 5
	y := NewIntVar(a.NewDomain(2, 4))  // size 3, lb 2
	z := NewIntVar(a.NewDomain(0, 20)) // size 21, lb 0
	vars := []IntVar{x, y, z}

	// FirstFail picks y (size 3).
	ff := FirstFailBrancher(vars)
	if p, ok := ff.NextDecision(a); !ok || p != y.LE(2) {
		t.Fatalf("FirstFail = (%s, %v), want [y <= 2]", p, ok)
	}

	// SmallestMin picks z (lb 0).
	sm := SmallestMinBrancher(vars)
	if p, ok := sm.NextDecision(a); !ok || p != z.LE(0) {
		t.Fatalf("SmallestMin = (%s, %v), want [z <= 0]", p, ok)
	}

	// Lexicographic picks x (first in order).
	lex := LexicographicBrancher(vars)
	if p, ok := lex.NextDecision(a); !ok || p != x.LE(5) {
		t.Fatalf("Lexicographic = (%s, %v), want [x <= 5]", p, ok)
	}

	// Alternating switches between primary (FirstFail -> y) and secondary (SmallestMin -> z) on restart.
	alt := AlternatingBrancher(ff, sm)
	if p, ok := alt.NextDecision(a); !ok || p != y.LE(2) {
		t.Fatalf("Alternating before restart = (%s, %v), want [y <= 2]", p, ok)
	}
	rh, ok := alt.(RestartHook)
	if !ok {
		t.Fatal("AlternatingBrancher must implement RestartHook")
	}
	rh.OnRestart()
	if p, ok := alt.NextDecision(a); !ok || p != z.LE(0) {
		t.Fatalf("Alternating after 1st restart = (%s, %v), want [z <= 0]", p, ok)
	}
	rh.OnRestart()
	if p, ok := alt.NextDecision(a); !ok || p != y.LE(2) {
		t.Fatalf("Alternating after 2nd restart = (%s, %v), want [y <= 2]", p, ok)
	}

	// Negative-scale IntVar decision must strictly shrink domain.
	negX := x.Negate() // [-15, -5]
	lexNeg := LexicographicBrancher([]IntVar{negX})
	p, ok := lexNeg.NextDecision(a)
	if !ok || p != PredLowerBound(x.ID, 15) {
		t.Fatalf("negated Lexicographic = (%s, %v), want [x >= 15]", p, ok)
	}

	// Empty-slice constructors scan all domains in Assignments.
	if p, ok := FirstFailBrancher(nil).NextDecision(a); !ok || p != y.LE(2) {
		t.Fatalf("FirstFail(nil) = (%s, %v), want [y <= 2]", p, ok)
	}
	if p, ok := SmallestMinBrancher(nil).NextDecision(a); !ok || p != z.LE(0) {
		t.Fatalf("SmallestMin(nil) = (%s, %v), want [z <= 0]", p, ok)
	}
	if p, ok := LexicographicBrancher(nil).NextDecision(a); !ok || p != x.LE(5) {
		t.Fatalf("Lexicographic(nil) = (%s, %v), want [x <= 5]", p, ok)
	}
}

func TestVSIDSBrancherRescaleAndStandaloneBacktrackFallback(t *testing.T) {
	a := NewAssignments()
	x := a.NewDomain(0, 5)
	y := a.NewDomain(0, 5)

	b := NewVSIDSBrancher(0.5, false)
	b.OnNewVar(x)
	b.OnNewVar(y)

	// Trigger activity rescaling (> 1e100) via repeated decay + bump.
	for range 340 {
		b.OnDecay()
		b.OnConflictVar(y)
	}
	if b.activities[y] > activityRescaleThreshold || b.activities[y] <= 0 {
		t.Fatalf("expected rescaled positive activity, got %g", b.activities[y])
	}

	// Assign both variables, pop them from heap, then backtrack Assignments
	// directly without calling OnBacktrack to verify the fallback scan.
	a.NewDecisionLevel()
	a.PostDecision(PredEqual(x, 1))
	a.PostDecision(PredEqual(y, 2))
	if _, ok := b.NextDecision(a); ok {
		t.Fatal("expected no decision when all variables are assigned")
	}
	a.BacktrackTo(0)
	if p, ok := b.NextDecision(a); !ok || p.Domain() != y {
		t.Fatalf("expected fallback scan to recover highest-activity y, got (%s, %v)", p, ok)
	}
}
