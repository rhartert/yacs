package engine

import "testing"

func TestResolutionResolver1UIPAndMinimization(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)
	res := NewResolutionResolver()

	// Create 4 variables.
	x := a.NewDomain(0, 10)
	y := a.NewDomain(0, 10)
	z := a.NewDomain(0, 10)
	w := a.NewDomain(0, 10)

	// DL 1: decide [x >= 5], propagate [y >= 5] from [x >= 5].
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(x, 5))
	a.Post(PredLowerBound(y, 5), a.Reasons().PushSingle(PredLowerBound(x, 5)))

	// DL 2: decide [z >= 4], propagate [w >= 4] from {[x >= 5], [z >= 4]},
	// and conflict on {[y >= 5], [w >= 4], [z >= 4]}.
	// Notice [y >= 5] is implied by [x >= 5] (both at DL 1), so recursive
	// minimization must eliminate [y >= 5]!
	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(z, 4))
	a.Post(PredLowerBound(w, 4), a.Reasons().PushTwo(PredLowerBound(x, 5), PredLowerBound(z, 4)))

	conflict := []Predicate{
		PredLowerBound(y, 5),
		PredLowerBound(w, 4),
		PredLowerBound(z, 4),
	}

	bumped := make(map[DomainID]int)
	learned, btLevel, lbd := res.Analyze(a, np, conflict, false, func(id DomainID) {
		bumped[id]++
	})

	if btLevel != 1 {
		t.Fatalf("backtrackLevel = %d, want 1", btLevel)
	}
	if lbd != 2 {
		t.Fatalf("lbd = %d, want 2", lbd)
	}
	// Expected learned nogood: {[z >= 4], [x >= 5]} (with [y >= 5] minimized out).
	if len(learned) != 2 {
		t.Fatalf("expected minimized learned nogood of length 2, got %v", learned)
	}
	if learned[0] != PredLowerBound(z, 4) || learned[1] != PredLowerBound(x, 5) {
		t.Fatalf("learned = %v, want [[z >= 4] [x >= 5]]", learned)
	}
	if bumped[x] == 0 || bumped[z] == 0 || bumped[w] == 0 {
		t.Fatalf("expected conflict variables bumped, got %v", bumped)
	}
}

func TestResolutionResolverCPIPEarlyStopVs1UIP(t *testing.T) {
	buildScenario := func(domainUB int32) (*Assignments, *NogoodPropagator, DomainID, DomainID, []Predicate) {
		a := NewAssignments()
		np := NewNogoodPropagator(0.999)

		d := a.NewDomain(0, 10)
		x := a.NewDomain(0, domainUB)
		y := a.NewDomain(0, 10)

		// DL 1: decide [y >= 1].
		a.NewDecisionLevel()
		a.PostDecision(PredLowerBound(y, 1))

		// DL 2: decide [d >= 1], propagate BOTH [x >= 5] and [x <= 10] (small range
		// or wide range depending on domainUB/bounds), causing conflict on x + y.
		a.NewDecisionLevel()
		a.PostDecision(PredLowerBound(d, 1))
		a.Post(PredLowerBound(x, 5), a.Reasons().PushSingle(PredLowerBound(d, 1)))
		a.Post(PredUpperBound(x, 10), a.Reasons().PushSingle(PredLowerBound(d, 1)))

		conflict := []Predicate{
			PredLowerBound(x, 5),
			PredUpperBound(x, 10),
			PredLowerBound(y, 1),
		}
		return a, np, d, x, conflict
	}

	// Small interior range [5, 10] (width 5 <= 64): CPIP stops at x!
	a, np, d, x, conflict := buildScenario(20)
	res := NewResolutionResolver()
	learnedCPIP, btCPIP, _ := res.Analyze(a, np, conflict, true, nil)
	if btCPIP != 1 {
		t.Fatalf("CPIP btLevel = %d, want 1", btCPIP)
	}
	if len(learnedCPIP) != 3 {
		t.Fatalf("expected CPIP cut of len 3 on x+y, got %v", learnedCPIP)
	}
	if learnedCPIP[0].Domain() != x || learnedCPIP[1].Domain() != x {
		t.Fatalf("expected CPIP to stop on single variable x, got %v", learnedCPIP)
	}

	// Pure 1UIP (useCPIP=false) must resolve all the way past x to decision d.
	learned1UIP, bt1UIP, _ := res.Analyze(a, np, conflict, false, nil)
	if bt1UIP != 1 {
		t.Fatalf("1UIP btLevel = %d, want 1", bt1UIP)
	}
	if len(learned1UIP) != 2 || learned1UIP[0].Domain() != d {
		t.Fatalf("expected 1UIP cut on decision d, got %v", learned1UIP)
	}

	// Wide interior range [100, 300] (width 200 > 64) with lbAtBT=0, ubAtBT=500:
	// CPIP must NOT stop at x (would not propagate at btLevel=1) and must resolve to d!
	aWide := NewAssignments()
	npWide := NewNogoodPropagator(0.999)
	dW := aWide.NewDomain(0, 10)
	xW := aWide.NewDomain(0, 500)
	yW := aWide.NewDomain(0, 10)

	aWide.NewDecisionLevel()
	aWide.PostDecision(PredLowerBound(yW, 1))
	aWide.NewDecisionLevel()
	aWide.PostDecision(PredLowerBound(dW, 1))
	aWide.Post(PredLowerBound(xW, 100), aWide.Reasons().PushSingle(PredLowerBound(dW, 1)))
	aWide.Post(PredUpperBound(xW, 300), aWide.Reasons().PushSingle(PredLowerBound(dW, 1)))

	wideConflict := []Predicate{
		PredLowerBound(xW, 100),
		PredUpperBound(xW, 300),
		PredLowerBound(yW, 1),
	}
	learnedWide, _, _ := res.Analyze(aWide, npWide, wideConflict, true, nil)
	if len(learnedWide) != 2 || learnedWide[0].Domain() != dW {
		t.Fatalf("CPIP must not stop on non-propagating wide interior range; got %v", learnedWide)
	}
}

func TestResolutionResolverPredEQDecisionStop(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)
	res := NewResolutionResolver()

	x := a.NewDomain(0, 10)
	y := a.NewDomain(0, 10)

	a.NewDecisionLevel()
	a.PostDecision(PredLowerBound(y, 1))

	// Interior PredEQ decision records a single PredEQ IsDecision trail entry
	// whose [x >= 5] and [x <= 5] bounds both resolve at DecisionTrailPos().
	a.NewDecisionLevel()
	a.PostDecision(PredEqual(x, 5))

	conflict := []Predicate{
		PredEqual(x, 5),
		PredLowerBound(y, 1),
	}
	learned, btLevel, _ := res.Analyze(a, np, conflict, false, nil)
	if btLevel != 1 {
		t.Fatalf("btLevel = %d, want 1", btLevel)
	}
	// Must stop at decision and recombine [x >= 5] ∧ [x <= 5] into [x == 5].
	if len(learned) != 2 || learned[0] != PredEqual(x, 5) || learned[1] != PredLowerBound(y, 1) {
		t.Fatalf("expected {[x == 5], [y >= 1]}, got %v", learned)
	}

	// Backtrack to btLevel and ensure AddLearned unit-propagates x != 5.
	a.BacktrackTo(btLevel)
	if _, ok := np.AddLearned(a, learned, 2); !ok {
		t.Fatal("AddLearned failed")
	}
	if a.Contains(x, 5) {
		t.Fatal("expected learned nogood to remove value 5 from x at btLevel")
	}
}

func TestResolutionResolverAssumptionsCore(t *testing.T) {
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)
	res := NewResolutionResolver()

	x := a.NewDomain(0, 10)
	y := a.NewDomain(0, 10)
	z := a.NewDomain(0, 10)
	w := a.NewDomain(0, 10)

	a1 := PredLowerBound(x, 5)
	a2 := PredLowerBound(y, 5) // irrelevant assumption
	a3 := PredEqual(z, 3)

	assumpSet := map[Predicate]bool{a1: true, a2: true, a3: true}

	a.NewDecisionLevel()
	a.PostDecision(a1)
	a.NewDecisionLevel()
	a.PostDecision(a2)
	a.NewDecisionLevel()
	a.PostDecision(a3)
	// Derive [w >= 8] from {a1, [z >= 3]}.
	a.Post(PredLowerBound(w, 8), a.Reasons().PushTwo(a1, PredLowerBound(z, 3)))

	// Conflict on {[w >= 8], [z <= 3]} -> depends only on a1 and a3 (not a2!).
	core := res.AnalyzeAssumptionsConflict(a, np, []Predicate{
		PredLowerBound(w, 8),
		PredUpperBound(z, 3),
	}, assumpSet)

	if len(core) != 2 {
		t.Fatalf("expected 2-element UNSAT core {a1, a3}, got %v", core)
	}
	hasA1, hasA3 := false, false
	for _, p := range core {
		if p == a1 {
			hasA1 = true
		}
		if p == a3 {
			hasA3 = true
		}
		if p == a2 {
			t.Fatalf("irrelevant assumption %s must not be in UNSAT core", a2)
		}
	}
	if !hasA1 || !hasA3 {
		t.Fatalf("core missing expected assumptions: %v", core)
	}
}

func TestResolutionResolverMinimizeNoSelfJustification(t *testing.T) {
	// Regression test for cross-candidate minState cache poisoning:
	// DL 0: x in [0, 10] with holes 3, 4.
	// DL 1: decide [d1 >= 1] -> [x >= 3] -> hole-skip [x >= 5] (reason {[x >= 3], [x != 3], [x != 4]}).
	// DL 2: decide [d2 >= 1] -> [c >= 1] (reason {[x >= 3], [d2 >= 1]}).
	// DL 3: decide [z >= 1], conflict {[z >= 1], [c >= 1], [x >= 5]}.
	// Testing [c >= 1] first sees [x >= 3] entailed by surviving [x >= 5], then keeps [c >= 1].
	// Testing [x >= 5] next MUST NOT reuse that cached state to delete [x >= 5] itself!
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)
	res := NewResolutionResolver()

	x := a.NewDomain(0, 10)
	d1 := a.NewDomain(0, 1)
	d2 := a.NewDomain(0, 1)
	c := a.NewDomain(0, 1)
	z := a.NewDomain(0, 1)

	a.Post(PredNotEqual(x, 3), NoReason)
	a.Post(PredNotEqual(x, 4), NoReason)

	a.NewDecisionLevel() // DL 1
	a.PostDecision(PredLowerBound(d1, 1))
	a.Post(PredLowerBound(x, 3), a.Reasons().PushSingle(PredLowerBound(d1, 1)))
	if a.LowerBound(x) != 5 {
		t.Fatalf("expected hole-skip LB(x)=5, got %d", a.LowerBound(x))
	}

	a.NewDecisionLevel() // DL 2
	a.PostDecision(PredLowerBound(d2, 1))
	a.Post(PredLowerBound(c, 1), a.Reasons().PushTwo(PredLowerBound(x, 3), PredLowerBound(d2, 1)))

	a.NewDecisionLevel() // DL 3
	a.PostDecision(PredLowerBound(z, 1))

	conflict := []Predicate{
		PredLowerBound(z, 1),
		PredLowerBound(c, 1),
		PredLowerBound(x, 5),
	}
	learned, btLevel, _ := res.Analyze(a, np, conflict, false, nil)
	if btLevel != 2 {
		t.Fatalf("btLevel = %d, want 2", btLevel)
	}
	hasX5 := false
	for _, p := range learned {
		if p == PredLowerBound(x, 5) {
			hasX5 = true
		}
	}
	if !hasX5 {
		t.Fatalf("unsound self-justification deleted [x >= 5] from learned nogood: %v", learned)
	}
}

func TestResolutionResolverPredEQDecisionWideLiftedFallback(t *testing.T) {
	// Lifted wide conflict {[x >= 100], [x <= 300], [y >= 1]} on a PredEQ(x, 200)
	// decision with x ∈ [0, 500] at DL 1 would NOT propagate at DL 1 (width 200 > 64).
	// Both 1UIP and CPIP must fall back to [x == 200] so AddLearned propagates [x != 200].
	for _, useCPIP := range []bool{false, true} {
		a := NewAssignments()
		np := NewNogoodPropagator(0.999)
		res := NewResolutionResolver()

		x := a.NewDomain(0, 500)
		y := a.NewDomain(0, 1)

		a.NewDecisionLevel() // DL 1
		a.PostDecision(PredLowerBound(y, 1))

		a.NewDecisionLevel() // DL 2
		a.PostDecision(PredEqual(x, 200))

		conflict := []Predicate{
			PredLowerBound(x, 100),
			PredUpperBound(x, 300),
			PredLowerBound(y, 1),
		}
		learned, btLevel, _ := res.Analyze(a, np, conflict, useCPIP, nil)
		if btLevel != 1 {
			t.Fatalf("useCPIP=%v: btLevel=%d, want 1", useCPIP, btLevel)
		}
		if len(learned) != 2 || learned[0] != PredEqual(x, 200) || learned[1] != PredLowerBound(y, 1) {
			t.Fatalf("useCPIP=%v: expected asserting {[x == 200], [y >= 1]}, got %v", useCPIP, learned)
		}

		a.BacktrackTo(btLevel)
		if _, ok := np.AddLearned(a, learned, 2); !ok {
			t.Fatalf("useCPIP=%v: AddLearned failed", useCPIP)
		}
		if a.Contains(x, 200) {
			t.Fatalf("useCPIP=%v: learned nogood failed to remove 200 from x at btLevel", useCPIP)
		}
	}
}

func TestResolutionResolverPromoteAndNEMinimization(t *testing.T) {
	// Exercise promoteMaxPrevDL (all conflict literals below curDL) together
	// with PredNE minimization and O(1) varBoundsSummary removal.
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)
	res := NewResolutionResolver()

	x := a.NewDomain(0, 10)
	y := a.NewDomain(0, 10)
	z := a.NewDomain(0, 10)
	d := a.NewDomain(0, 1)

	a.NewDecisionLevel() // DL 1
	a.PostDecision(PredNotEqual(x, 3))
	a.Post(PredNotEqual(y, 4), a.Reasons().PushSingle(PredNotEqual(x, 3)))

	a.NewDecisionLevel() // DL 2
	a.PostDecision(PredLowerBound(z, 2))
	a.Post(PredLowerBound(z, 5), a.Reasons().PushTwo(PredLowerBound(z, 2), PredNotEqual(y, 4)))

	a.NewDecisionLevel() // DL 3 (unused by conflict predicates -> triggers promoteMaxPrevDL)
	a.PostDecision(PredLowerBound(d, 1))

	conflict := []Predicate{
		PredLowerBound(z, 5),
		PredNotEqual(y, 4),
		PredNotEqual(x, 3),
	}
	learned, btLevel, lbd := res.Analyze(a, np, conflict, false, nil)
	if btLevel != 1 {
		t.Fatalf("btLevel = %d, want 1", btLevel)
	}
	if lbd != 2 {
		t.Fatalf("lbd = %d, want 2", lbd)
	}
	// promoteMaxPrevDL lifts DL 2 as curDL; 1UIP stops at the single DL-2
	// predicate [z >= 5], and minimization drops [y != 4] (entailed by [x != 3]).
	if len(learned) != 2 || learned[0] != PredLowerBound(z, 5) || learned[1] != PredNotEqual(x, 3) {
		t.Fatalf("learned = %v, want [[z >= 5] [x != 3]]", learned)
	}
}

func BenchmarkResolutionResolverAnalyze(b *testing.B) {
	// Build a realistic conflict DAG spanning 20 decision levels with shared
	// propagation chains so both resolution and recursive minimization are exercised.
	const (
		numLevels   = 20
		varsPerLvl  = 8
		conflictFan = 6
	)
	a := NewAssignments()
	np := NewNogoodPropagator(0.999)
	res := NewResolutionResolver()

	vars := make([][]DomainID, numLevels)
	for lvl := range numLevels {
		vars[lvl] = make([]DomainID, varsPerLvl)
		for j := range varsPerLvl {
			vars[lvl][j] = a.NewDomain(0, 100)
		}
	}

	for lvl := range numLevels {
		a.NewDecisionLevel()
		a.PostDecision(PredLowerBound(vars[lvl][0], 10))
		for j := 1; j < varsPerLvl; j++ {
			var reason ReasonRef
			switch {
			case lvl > 0 && j >= 2:
				reason = a.Reasons().Push([]Predicate{
					PredLowerBound(vars[lvl][j-1], 10),
					PredLowerBound(vars[lvl-1][j-1], 10),
					PredLowerBound(vars[lvl-1][0], 10),
				})
			case lvl > 0:
				reason = a.Reasons().PushTwo(
					PredLowerBound(vars[lvl][j-1], 10),
					PredLowerBound(vars[lvl-1][j], 10),
				)
			default:
				reason = a.Reasons().PushSingle(PredLowerBound(vars[lvl][j-1], 10))
			}
			a.Post(PredLowerBound(vars[lvl][j], 10), reason)
		}
	}

	conflict := make([]Predicate, 0, conflictFan+numLevels)
	conflict = append(conflict,
		PredLowerBound(vars[numLevels-1][varsPerLvl-1], 10),
		PredLowerBound(vars[numLevels-1][varsPerLvl-2], 10),
	)
	for lvl := 1; lvl < numLevels-1; lvl++ {
		conflict = append(conflict, PredLowerBound(vars[lvl][varsPerLvl-1], 10))
		if lvl%2 == 0 {
			conflict = append(conflict, PredLowerBound(vars[lvl][varsPerLvl-2], 10))
		}
		if lvl%3 == 0 {
			conflict = append(conflict, PredLowerBound(vars[lvl][varsPerLvl-3], 10))
		}
	}

	b.ReportAllocs()
	b.ResetTimer()
	for b.Loop() {
		res.Analyze(a, np, conflict, false, nil)
	}
}
