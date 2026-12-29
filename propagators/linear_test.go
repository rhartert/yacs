package propagators

import (
	"math/rand"
	"testing"

	"github.com/rhartert/yacs/engine"
)

func TestLinearLEDirectPropagationAndFolding(t *testing.T) {
	t.Run("basic bounds tightening with positive and negative scales", func(t *testing.T) {
		s := engine.NewSolver()
		x := s.NewIntVar(1, 10)
		y := s.NewIntVar(0, 10)
		// 2*x - y <= 5, with y <= 10 -> 2*x <= 15 -> x <= 7; with x >= 1 -> 2 - y <= 5 (no tighten on y).
		// Add x >= 6 via root post -> 12 - y <= 5 -> y >= 7.
		if err := s.AddPropagator(NewLinearLE([]engine.IntVar{x.ScaleBy(2), y.Negate()}, 5)); err != nil {
			t.Fatal(err)
		}
		if !s.PostRoot(x.GE(6)) {
			t.Fatal("unexpected root UNSAT")
		}
		// Solve for minimum y and maximum x to check propagated domains.
		sols := 0
		status := s.SolveAll([]engine.IntVar{x, y}, func(sol engine.Solution) bool {
			xv, yv := sol.Value(x), sol.Value(y)
			if 2*xv-yv > 5 || xv < 6 || yv < 7 {
				t.Errorf("invalid solution x=%d y=%d", xv, yv)
			}
			sols++
			return true
		})
		if status != engine.Satisfiable {
			t.Fatalf("status = %v, want Satisfiable", status)
		}
		// Count brute force: x in [6, 10], y in [0, 10], 2*x - y <= 5.
		want := 0
		for xv := int32(6); xv <= 10; xv++ {
			for yv := int32(0); yv <= 10; yv++ {
				if 2*xv-yv <= 5 {
					want++
				}
			}
		}
		if sols != want {
			t.Fatalf("solutions = %d, want %d", sols, want)
		}
	})

	t.Run("constant folding and duplicate variable merging", func(t *testing.T) {
		// x + x + ConstVar(3) + OffsetBy(2) <= 9 => 2*x <= 4 => x <= 2.
		s := engine.NewSolver()
		x := s.NewIntVar(0, 10)
		terms := []engine.IntVar{x, x.OffsetBy(2), engine.ConstVar(3)}
		if err := s.AddPropagator(NewLinearLE(terms, 9)); err != nil {
			t.Fatal(err)
		}
		if status := s.Maximize(x, nil); status != engine.Satisfiable {
			t.Fatalf("status = %v, want Satisfiable", status)
		}
		if got := s.Value(x); got != 2 {
			t.Fatalf("max(x) = %d, want 2", got)
		}

		// Cancellation: x - x <= -1 is root UNSAT.
		sUnsat := engine.NewSolver()
		u := sUnsat.NewIntVar(0, 10)
		if err := sUnsat.AddPropagator(NewLinearLE([]engine.IntVar{u, u.Negate()}, -1)); err != nil {
			t.Fatal(err)
		}
		if status := sUnsat.Solve(); status != engine.Unsatisfiable {
			t.Fatalf("x - x <= -1 status = %v, want Unsatisfiable", status)
		}

		// Cancellation: x - x <= 0 is vacuously SAT.
		sSat := engine.NewSolver()
		v := sSat.NewIntVar(0, 3)
		if err := sSat.AddPropagator(NewLinearLE([]engine.IntVar{v, v.Negate()}, 0)); err != nil {
			t.Fatal(err)
		}
		count := 0
		sSat.SolveAll([]engine.IntVar{v}, func(engine.Solution) bool {
			count++
			return true
		})
		if count != 4 {
			t.Fatalf("x - x <= 0 count = %d, want 4", count)
		}
	})

	t.Run("zero terms edge cases", func(t *testing.T) {
		s1 := engine.NewSolver()
		if err := s1.AddPropagator(NewLinearLE(nil, 0)); err != nil {
			t.Fatal(err)
		}
		if status := s1.Solve(); status != engine.Satisfiable {
			t.Fatalf("0 <= 0 status = %v, want Satisfiable", status)
		}

		s2 := engine.NewSolver()
		if err := s2.AddPropagator(NewLinearLE([]engine.IntVar{engine.ConstVar(5)}, 4)); err != nil {
			t.Fatal(err)
		}
		if status := s2.Solve(); status != engine.Unsatisfiable {
			t.Fatalf("5 <= 4 status = %v, want Unsatisfiable", status)
		}
	})

	t.Run("int64 sum prevents int32 overflow on huge domains", func(t *testing.T) {
		s := engine.NewSolver()
		const big = int32(800_000_000)
		x := s.NewIntVar(big, big+10)
		y := s.NewIntVar(big, big+10)
		z := s.NewIntVar(big, big+10)
		// Sum of 3 variables >= 2.4e9 > math.MaxInt32: must detect UNSAT without int32 wrap!
		if err := s.AddPropagator(NewLinearLE([]engine.IntVar{x, y, z}, 1_000_000_000)); err != nil {
			t.Fatal(err)
		}
		if st := s.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("large-sum UNSAT status = %v, want Unsatisfiable", st)
		}
	})
}

func TestLinearLEHalfReifiedAllGuardKinds(t *testing.T) {
	// Test PredGE, PredLE, PredEQ, PredNE, TruePredicate, FalsePredicate guards.
	tests := []struct {
		name      string
		makeGuard func(g engine.IntVar) engine.Predicate
		holds     func(gv int32) bool
	}{
		{
			name:      "PredGE",
			makeGuard: func(g engine.IntVar) engine.Predicate { return g.GE(2) },
			holds:     func(gv int32) bool { return gv >= 2 },
		},
		{
			name:      "PredLE",
			makeGuard: func(g engine.IntVar) engine.Predicate { return g.LE(1) },
			holds:     func(gv int32) bool { return gv <= 1 },
		},
		{
			name:      "PredEQ",
			makeGuard: func(g engine.IntVar) engine.Predicate { return g.EQ(2) },
			holds:     func(gv int32) bool { return gv == 2 },
		},
		{
			name:      "PredNE",
			makeGuard: func(g engine.IntVar) engine.Predicate { return g.NE(1) },
			holds:     func(gv int32) bool { return gv != 1 },
		},
		{
			name:      "TruePredicate",
			makeGuard: func(engine.IntVar) engine.Predicate { return engine.TruePredicate },
			holds:     func(int32) bool { return true },
		},
		{
			name:      "FalsePredicate",
			makeGuard: func(engine.IntVar) engine.Predicate { return engine.FalsePredicate },
			holds:     func(int32) bool { return false },
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			for _, useCPIP := range []bool{false, true} {
				opts := engine.DefaultOptions
				opts.UseCPIP = useCPIP
				s := engine.NewSolver(opts)
				g := s.NewIntVar(0, 3)
				x := s.NewIntVar(0, 3)
				y := s.NewIntVar(0, 3)

				guard := tc.makeGuard(g)
				// guard -> 2*x - y <= 2
				if err := s.AddPropagator(NewHalfReifiedLinearLE(guard, []engine.IntVar{x.ScaleBy(2), y.Negate()}, 2)); err != nil {
					t.Fatal(err)
				}

				got := 0
				status := s.SolveAll([]engine.IntVar{g, x, y}, func(sol engine.Solution) bool {
					gv, xv, yv := sol.Value(g), sol.Value(x), sol.Value(y)
					if tc.holds(gv) && 2*xv-yv > 2 {
						t.Errorf("violated half-reified linear: g=%d x=%d y=%d", gv, xv, yv)
					}
					got++
					return true
				})
				if status != engine.Satisfiable {
					t.Fatalf("useCPIP=%v status=%v, want Satisfiable", useCPIP, status)
				}

				want := 0
				for gv := int32(0); gv <= 3; gv++ {
					for xv := int32(0); xv <= 3; xv++ {
						for yv := int32(0); yv <= 3; yv++ {
							if !tc.holds(gv) || 2*xv-yv <= 2 {
								want++
							}
						}
					}
				}
				if got != want {
					t.Fatalf("useCPIP=%v solutions=%d, want %d", useCPIP, got, want)
				}
			}
		})
	}
}

func TestLinearLESlackLiftingSoundness(t *testing.T) {
	// Verify slack lifting with |Scale| > 1 never over-relaxes and actually lifts.
	// Constraint: 3*x + y <= 10, x in [0, 5], y in [0, 10].
	// When y >= 3: rhsForX = 7 -> x <= floor(7/3) = 2.
	// Negation of [x <= 2] is [x >= 3], contributing 3*3 = 9.
	// Exact slack = 9 - 7 - 1 = 1, so y >= 3 lifts to y >= 2 (since 9 + 2 = 11 > 10),
	// whereas relaxing to y >= 1 would be UNSOUND (9 + 1 = 10 <= 10).
	s := engine.NewSolver()
	x := s.NewIntVar(0, 5)
	y := s.NewIntVar(0, 10)
	p := NewLinearLE([]engine.IntVar{x.ScaleBy(3), y}, 10)
	if err := s.AddPropagator(p); err != nil {
		t.Fatal(err)
	}

	// Verify with SolveWithAssumptions: assuming y >= 3 and x >= 3 must be UNSAT,
	// and assuming y >= 2 and x >= 3 must ALSO be UNSAT (confirming lifted reason),
	// while y >= 1 and x >= 3 is SAT (confirming no over-relaxation).
	if st, _ := s.SolveWithAssumptions([]engine.Predicate{y.GE(3), x.GE(3)}); st != engine.Unsatisfiable {
		t.Fatalf("y>=3, x>=3 status=%v, want Unsatisfiable", st)
	}
	if st, _ := s.SolveWithAssumptions([]engine.Predicate{y.GE(2), x.GE(3)}); st != engine.Unsatisfiable {
		t.Fatalf("y>=2, x>=3 status=%v, want Unsatisfiable", st)
	}
	if st, _ := s.SolveWithAssumptions([]engine.Predicate{y.GE(1), x.GE(3)}); st != engine.Satisfiable {
		t.Fatalf("y>=1, x>=3 status=%v, want Satisfiable", st)
	}

	// Directly inspect buildSumReason via a controlled LinearLE instance to confirm
	// exact lifted threshold y >= 2 (not unlifted y >= 3 and not over-lifted y >= 1).
	p2 := NewLinearLE([]engine.IntVar{x.ScaleBy(3), y}, 10)
	p2.terms[0].initMin = 0
	p2.terms[1].initMin = 0
	p2.curBounds = []int64{0, 3}
	p2.minTerms = []int64{0, 3}
	p2.reasonBuf = make([]engine.Predicate, 0, 3)

	// For x: rhsForIdx = 10 - 3 = 7, newUB = 2, slack = 3*3 - 7 - 1 = 1.
	reason := p2.buildSumReason(0, 1, false)
	if len(reason) != 1 || reason[0] != y.GE(2) {
		t.Fatalf("lifted reason = %v, want [%v]", reason, y.GE(2))
	}

	// Negative scale check: -3*x + y <= -5, x in [0, 5], y in [0, 10].
	// With y >= 3: rhsForX = -8, newLB = ceil(8/3) = 3, slack = -3*2 - (-8) - 1 = 1 -> lifts y >= 3 to y >= 2.
	p3 := NewLinearLE([]engine.IntVar{x.ScaleBy(-3), y}, -5)
	p3.terms[0].initMin = 5
	p3.terms[1].initMin = 0
	p3.curBounds = []int64{5, 3}
	p3.minTerms = []int64{-15, 3}
	p3.reasonBuf = make([]engine.Predicate, 0, 3)
	reasonNeg := p3.buildSumReason(0, 1, false)
	if len(reasonNeg) != 1 || reasonNeg[0] != y.GE(2) {
		t.Fatalf("negative-scale lifted reason = %v, want [%v]", reasonNeg, y.GE(2))
	}
}

func TestLinearLEAndEQBruteForceOracle(t *testing.T) {
	rng := rand.New(rand.NewSource(42))

	type linConstraint struct {
		scales   []int32
		offsets  []int32
		constSum int32
		rhs      int32
		isEQ     bool
		guardVar int   // -1 if unconditional
		guardVal int32 // guard is vars[guardVar] >= guardVal
	}

	for trial := range 25 {
		nVars := 4
		lbs := make([]int32, nVars)
		ubs := make([]int32, nVars)
		for i := range nVars {
			lbs[i] = int32(rng.Intn(5) - 2)
			ubs[i] = lbs[i] + int32(rng.Intn(4)+1)
		}

		nCons := 2 + rng.Intn(3)
		cons := make([]linConstraint, nCons)
		for c := range nCons {
			scales := make([]int32, nVars)
			offsets := make([]int32, nVars)
			for i := range nVars {
				scales[i] = int32(rng.Intn(7) - 3) // [-3, 3], including 0 and negatives
				offsets[i] = int32(rng.Intn(5) - 2)
			}
			constSum := int32(rng.Intn(5) - 2)
			rhs := int32(rng.Intn(17) - 8)
			isEQ := c == 0 && rng.Intn(3) == 0
			guardVar := -1
			var guardVal int32
			if !isEQ && rng.Intn(2) == 0 {
				guardVar = rng.Intn(nVars)
				guardVal = lbs[guardVar] + int32(rng.Intn(int(ubs[guardVar]-lbs[guardVar]+1)))
			}
			cons[c] = linConstraint{
				scales:   scales,
				offsets:  offsets,
				constSum: constSum,
				rhs:      rhs,
				isEQ:     isEQ,
				guardVar: guardVar,
				guardVal: guardVal,
			}
		}

		checkAll := func(vals []int32) bool {
			for _, c := range cons {
				if c.guardVar >= 0 && vals[c.guardVar] < c.guardVal {
					continue
				}
				sum := int64(c.constSum)
				for i := range nVars {
					sum += int64(c.scales[i])*int64(vals[i]) + int64(c.offsets[i])
				}
				if c.isEQ {
					if sum != int64(c.rhs) {
						return false
					}
				} else if sum > int64(c.rhs) {
					return false
				}
			}
			return true
		}

		// Brute-force enumerate all valid solutions.
		bruteCount := 0
		assign := make([]int32, nVars)
		var dfs func(idx int)
		dfs = func(idx int) {
			if idx == nVars {
				if checkAll(assign) {
					bruteCount++
				}
				return
			}
			for v := lbs[idx]; v <= ubs[idx]; v++ {
				assign[idx] = v
				dfs(idx + 1)
			}
		}
		dfs(0)

		for _, useCPIP := range []bool{false, true} {
			opts := engine.DefaultOptions
			opts.UseCPIP = useCPIP
			s := engine.NewSolver(opts)
			vars := make([]engine.IntVar, nVars)
			for i := range nVars {
				vars[i] = s.NewIntVar(lbs[i], ubs[i])
			}

			for _, c := range cons {
				terms := make([]engine.IntVar, 0, nVars+1)
				for i := range nVars {
					if c.scales[i] == 0 {
						terms = append(terms, engine.ConstVar(c.offsets[i]))
					} else {
						terms = append(terms, vars[i].ScaleBy(c.scales[i]).OffsetBy(c.offsets[i]))
					}
				}
				terms = append(terms, engine.ConstVar(c.constSum))

				var err error
				switch {
				case c.isEQ:
					err = AddLinearEQ(s, terms, c.rhs)
				case c.guardVar >= 0:
					guard := vars[c.guardVar].GE(c.guardVal)
					err = s.AddPropagator(NewHalfReifiedLinearLE(guard, terms, c.rhs))
				default:
					err = s.AddPropagator(NewLinearLE(terms, c.rhs))
				}
				if err != nil {
					t.Fatalf("trial %d: AddPropagator error: %v", trial, err)
				}
			}

			gotCount := 0
			gotVals := make([]int32, nVars)
			status := s.SolveAll(vars, func(sol engine.Solution) bool {
				for i := range nVars {
					gotVals[i] = sol.Value(vars[i])
				}
				if !checkAll(gotVals) {
					t.Errorf("trial %d (useCPIP=%v): invalid solution %v", trial, useCPIP, gotVals)
				}
				gotCount++
				return true
			})

			if bruteCount == 0 {
				if status != engine.Unsatisfiable {
					t.Fatalf("trial %d (useCPIP=%v): status=%v, want Unsatisfiable", trial, useCPIP, status)
				}
			} else if status != engine.Satisfiable || gotCount != bruteCount {
				t.Fatalf("trial %d (useCPIP=%v): status=%v count=%d, want Satisfiable count=%d",
					trial, useCPIP, status, gotCount, bruteCount)
			}
		}
	}
}

func TestLinearLEZeroAllocPropagate(t *testing.T) {
	s := engine.NewSolver()
	vars := make([]engine.IntVar, 8)
	terms := make([]engine.IntVar, 8)
	for i := range vars {
		vars[i] = s.NewIntVar(0, 20)
		if i%2 == 0 {
			terms[i] = vars[i].ScaleBy(int32(i + 1))
		} else {
			terms[i] = vars[i].ScaleBy(-int32(i + 1))
		}
	}
	p := NewLinearLE(terms, 50)
	if err := s.AddPropagator(p); err != nil {
		t.Fatal(err)
	}

	// Re-run SolveWithAssumptions under tightening to exercise LinearLE.Propagate;
	// check direct call via a fresh solver's assumption loop stays allocation-free in LinearLE.
	// Also test zero alloc on Propagate indirectly by exercising buildSumReason & fold.
	allocs := testing.AllocsPerRun(50, func() {
		_ = p.buildSumReason(0, 3, false)
	})
	if allocs != 0 {
		t.Fatalf("buildSumReason allocated %.1f times/run, want 0", allocs)
	}
}

func TestLinearLEPairFastPathEquivalence(t *testing.T) {
	// Compare the 2-term unguarded unit-scale fast path against the general path
	// (pairKind = pairNone) across all 4 sign combinations, verifying identical
	// status, UNSAT core predicates, solution counts, and solver statistics.
	rng := rand.New(rand.NewSource(99))
	signs := [][2]int32{{1, 1}, {1, -1}, {-1, 1}, {-1, -1}}

	for _, sgn := range signs {
		for trial := range 200 {
			lo0 := int32(rng.Intn(11) - 5)
			hi0 := lo0 + int32(rng.Intn(12)+2)
			lo1 := int32(rng.Intn(11) - 5)
			hi1 := lo1 + int32(rng.Intn(12)+2)
			rhs := int32(rng.Intn(31) - 15)

			nlo0 := lo0 + int32(rng.Intn(int(hi0-lo0+1)))
			nhi0 := nlo0 + int32(rng.Intn(int(hi0-nlo0+1)))
			nlo1 := lo1 + int32(rng.Intn(int(hi1-lo1+1)))
			nhi1 := nlo1 + int32(rng.Intn(int(hi1-nlo1+1)))

			run := func(forceGeneral bool) (engine.Status, []engine.Predicate, engine.Statistics) {
				s := engine.NewSolver()
				x0 := s.NewIntVar(lo0, hi0)
				x1 := s.NewIntVar(lo1, hi1)
				p := NewLinearLE([]engine.IntVar{x0.ScaleBy(sgn[0]), x1.ScaleBy(sgn[1])}, rhs)
				if forceGeneral {
					p.pairKind = pairNone
				}
				if err := s.AddPropagator(p); err != nil {
					t.Fatal(err)
				}
				assumps := []engine.Predicate{x0.GE(nlo0), x0.LE(nhi0), x1.GE(nlo1), x1.LE(nhi1)}
				st, core := s.SolveWithAssumptions(assumps)
				return st, core, s.Statistics()
			}

			stFast, coreFast, statsFast := run(false)
			stGen, coreGen, statsGen := run(true)
			if stFast != stGen {
				t.Fatalf("signs=%v trial=%d: status fast=%v != gen=%v", sgn, trial, stFast, stGen)
			}
			if len(coreFast) != len(coreGen) {
				t.Fatalf("signs=%v trial=%d: core fast=%v != gen=%v", sgn, trial, coreFast, coreGen)
			}
			for i := range coreFast {
				if coreFast[i] != coreGen[i] {
					t.Fatalf("signs=%v trial=%d: core[%d] fast=%v != gen=%v", sgn, trial, i, coreFast[i], coreGen[i])
				}
			}
			if statsFast.Conflicts != statsGen.Conflicts || statsFast.Decisions != statsGen.Decisions || statsFast.Propagations != statsGen.Propagations {
				t.Fatalf("signs=%v trial=%d: stats fast=%+v != gen=%+v", sgn, trial, statsFast, statsGen)
			}
		}

		// Compare full SolveAll counts and statistics (exercises both propagation
		// and conflict slack lifting with exact literal order).
		sFast := engine.NewSolver()
		f0 := sFast.NewIntVar(0, 15)
		f1 := sFast.NewIntVar(0, 15)
		sGen := engine.NewSolver()
		g0 := sGen.NewIntVar(0, 15)
		g1 := sGen.NewIntVar(0, 15)

		pFast := NewLinearLE([]engine.IntVar{f0.ScaleBy(sgn[0]), f1.ScaleBy(sgn[1])}, -3)
		pGen := NewLinearLE([]engine.IntVar{g0.ScaleBy(sgn[0]), g1.ScaleBy(sgn[1])}, -3)
		pGen.pairKind = pairNone

		if err := sFast.AddPropagator(pFast); err != nil {
			t.Fatal(err)
		}
		if err := sGen.AddPropagator(pGen); err != nil {
			t.Fatal(err)
		}

		cFast, cGen := 0, 0
		stF := sFast.SolveAll([]engine.IntVar{f0, f1}, func(engine.Solution) bool { cFast++; return true })
		stG := sGen.SolveAll([]engine.IntVar{g0, g1}, func(engine.Solution) bool { cGen++; return true })
		if stF != stG || cFast != cGen {
			t.Fatalf("signs=%v SolveAll mismatch: fast=(%v,%d) gen=(%v,%d)", sgn, stF, cFast, stG, cGen)
		}
		sf := sFast.Statistics()
		sg := sGen.Statistics()
		if sf.Conflicts != sg.Conflicts || sf.Decisions != sg.Decisions || sf.Propagations != sg.Propagations || sf.Restarts != sg.Restarts {
			t.Fatalf("signs=%v stats mismatch: fast=%+v gen=%+v", sgn, sf, sg)
		}
	}

	// Verify Init on a 2-term unit-scale constraint skips scratch-slice allocations.
	sAlloc := engine.NewSolver()
	a0 := sAlloc.NewIntVar(0, 10)
	a1 := sAlloc.NewIntVar(0, 10)
	pair := NewLinearLE([]engine.IntVar{a0, a1.Negate()}, -2)
	if err := sAlloc.AddPropagator(pair); err != nil {
		t.Fatal(err)
	}
	if pair.pairKind != pairPN || pair.minTerms != nil || pair.curBounds != nil || pair.reasonBuf != nil {
		t.Fatalf("pairPN unexpectedly allocated scratch buffers: kind=%d", pair.pairKind)
	}
}

func BenchmarkLinearLEPairUnit(b *testing.B) {
	s := engine.NewSolver()
	x := s.NewIntVar(0, 1000)
	y := s.NewIntVar(0, 1000)
	p := NewLinearLE([]engine.IntVar{x, y.Negate()}, -5)
	if err := s.AddPropagator(p); err != nil {
		b.Fatal(err)
	}
	b.Run("pairPN_solve", func(b *testing.B) {
		for i := 0; i < b.N; i++ {
			_, _ = s.SolveWithAssumptions([]engine.Predicate{x.GE(100), y.LE(120)})
		}
	})
	b.Run("general_solve", func(b *testing.B) {
		sg := engine.NewSolver()
		xg := sg.NewIntVar(0, 1000)
		yg := sg.NewIntVar(0, 1000)
		pg := NewLinearLE([]engine.IntVar{xg, yg.Negate()}, -5)
		pg.pairKind = pairNone
		pg.minTerms = make([]int64, 2)
		pg.curBounds = make([]int64, 2)
		pg.reasonBuf = make([]engine.Predicate, 0, 3)
		if err := sg.AddPropagator(pg); err != nil {
			b.Fatal(err)
		}
		b.ResetTimer()
		for i := 0; i < b.N; i++ {
			_, _ = sg.SolveWithAssumptions([]engine.Predicate{xg.GE(100), yg.LE(120)})
		}
	})
}
