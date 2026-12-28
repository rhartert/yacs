package propagators

import (
	"math/rand"
	"slices"
	"testing"

	"github.com/rhartert/yacs/engine"
)

func TestNotEqualDirectAndEdgeCases(t *testing.T) {
	t.Run("constants and identical views", func(t *testing.T) {
		// x != x -> UNSAT
		s1 := engine.NewSolver()
		x1 := s1.NewIntVar(0, 5)
		if err := s1.AddPropagator(NewNotEqual(x1, x1)); err != nil {
			t.Fatal(err)
		}
		if st := s1.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("x != x status=%v, want Unsatisfiable", st)
		}

		// x != x + 1 -> SAT for all values
		s2 := engine.NewSolver()
		x2 := s2.NewIntVar(0, 3)
		if err := s2.AddPropagator(NewNotEqual(x2, x2.OffsetBy(1))); err != nil {
			t.Fatal(err)
		}
		cnt := 0
		s2.SolveAll([]engine.IntVar{x2}, func(engine.Solution) bool {
			cnt++
			return true
		})
		if cnt != 4 {
			t.Fatalf("x != x+1 count=%d, want 4", cnt)
		}

		// x != ConstVar(2)
		s3 := engine.NewSolver()
		x3 := s3.NewIntVar(0, 3)
		if err := s3.AddPropagator(NewNotEqual(x3, engine.ConstVar(2))); err != nil {
			t.Fatal(err)
		}
		cnt3 := 0
		s3.SolveAll([]engine.IntVar{x3}, func(sol engine.Solution) bool {
			if sol.Value(x3) == 2 {
				t.Errorf("x3 took forbidden value 2")
			}
			cnt3++
			return true
		})
		if cnt3 != 3 {
			t.Fatalf("x != 2 count=%d, want 3", cnt3)
		}

		// ConstVar(2) != ConstVar(2) -> UNSAT
		s4 := engine.NewSolver()
		if err := s4.AddPropagator(NewNotEqual(engine.ConstVar(2), engine.ConstVar(2))); err != nil {
			t.Fatal(err)
		}
		if st := s4.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("2 != 2 status=%v, want Unsatisfiable", st)
		}
	})

	t.Run("brute force oracle with negative scales", func(t *testing.T) {
		for _, useCPIP := range []bool{false, true} {
			opts := engine.DefaultOptions
			opts.UseCPIP = useCPIP
			s := engine.NewSolver(opts)
			x := s.NewIntVar(-2, 2)
			y := s.NewIntVar(-2, 2)
			z := s.NewIntVar(-2, 2)

			if err := s.AddPropagator(NewNotEqual(x, y.Negate())); err != nil {
				t.Fatal(err)
			}
			if err := s.AddPropagator(NewNotEqual(y.OffsetBy(1), z)); err != nil {
				t.Fatal(err)
			}
			if err := s.AddPropagator(NewNotEqual(x, z)); err != nil {
				t.Fatal(err)
			}

			want := 0
			for xv := int32(-2); xv <= 2; xv++ {
				for yv := int32(-2); yv <= 2; yv++ {
					for zv := int32(-2); zv <= 2; zv++ {
						if xv != -yv && yv+1 != zv && xv != zv {
							want++
						}
					}
				}
			}

			got := 0
			st := s.SolveAll([]engine.IntVar{x, y, z}, func(sol engine.Solution) bool {
				xv, yv, zv := sol.Value(x), sol.Value(y), sol.Value(z)
				if xv == -yv || yv+1 == zv || xv == zv {
					t.Errorf("invalid NotEqual solution (%d,%d,%d)", xv, yv, zv)
				}
				got++
				return true
			})
			if st != engine.Satisfiable || got != want {
				t.Fatalf("useCPIP=%v status=%v got=%d want=%d", useCPIP, st, got, want)
			}
		}
	})
}

func TestAllDifferentHallIntervalsAndLargeDomains(t *testing.T) {
	t.Run("reverse cascading forward checking", func(t *testing.T) {
		s := engine.NewSolver()
		x0 := s.NewIntVar(3, 4)
		x1 := s.NewIntVar(2, 3)
		x2 := s.NewIntVar(1, 2)
		x3 := s.NewIntVar(1, 1)
		if err := s.AddPropagator(NewAllDifferent([]engine.IntVar{x0, x1, x2, x3})); err != nil {
			t.Fatal(err)
		}
		if st := s.Solve(); st != engine.Satisfiable {
			t.Fatalf("status=%v, want Satisfiable", st)
		}
		if s.Value(x0) != 4 || s.Value(x1) != 3 || s.Value(x2) != 2 || s.Value(x3) != 1 {
			t.Fatalf("got (%d,%d,%d,%d), want (4,3,2,1)", s.Value(x0), s.Value(x1), s.Value(x2), s.Value(x3))
		}
		// Must be solved purely by root propagation with 0 decisions!
		if dec := s.Statistics().Decisions; dec != 0 {
			t.Fatalf("decisions=%d, want 0 (root FC cascade)", dec)
		}
	})

	t.Run("lower and upper Hall interval bounds pruning at root", func(t *testing.T) {
		// Lower Hall: x0, x1 in [1, 2] -> x2 in [1, 5] must tighten to [3, 5] with 0 decisions.
		s1 := engine.NewSolver()
		x0 := s1.NewIntVar(1, 2)
		x1 := s1.NewIntVar(1, 2)
		x2 := s1.NewIntVar(1, 5)
		if err := s1.AddPropagator(NewAllDifferent([]engine.IntVar{x0, x1, x2})); err != nil {
			t.Fatal(err)
		}
		if st, _ := s1.SolveWithAssumptions([]engine.Predicate{x2.LE(2)}); st != engine.Unsatisfiable {
			t.Fatalf("x2<=2 with Hall [1,2] status=%v, want Unsatisfiable", st)
		}
		if st := s1.Minimize(x2, nil); st != engine.Satisfiable || s1.Value(x2) != 3 {
			t.Fatalf("min(x2) = (%v, %d), want (Satisfiable, 3)", st, s1.Value(x2))
		}

		// Upper Hall: y0, y1 in [3, 4] -> y2 in [0, 4] must tighten to [0, 2].
		s2 := engine.NewSolver()
		y0 := s2.NewIntVar(3, 4)
		y1 := s2.NewIntVar(3, 4)
		y2 := s2.NewIntVar(0, 4)
		if err := s2.AddPropagator(NewAllDifferent([]engine.IntVar{y0, y1, y2})); err != nil {
			t.Fatal(err)
		}
		if st := s2.Maximize(y2, nil); st != engine.Satisfiable || s2.Value(y2) != 2 {
			t.Fatalf("max(y2) = (%v, %d), want (Satisfiable, 2)", st, s2.Value(y2))
		}
	})

	t.Run("chained nested Hall intervals and Hall overload", func(t *testing.T) {
		// x0, x1 in [1, 2], x2 in [1, 3] => Hall [1, 3] => x3 in [2, 6] pruned to >= 4!
		s := engine.NewSolver()
		x0 := s.NewIntVar(1, 2)
		x1 := s.NewIntVar(1, 2)
		x2 := s.NewIntVar(1, 3)
		x3 := s.NewIntVar(2, 6)
		if err := s.AddPropagator(NewAllDifferent([]engine.IntVar{x0, x1, x2, x3})); err != nil {
			t.Fatal(err)
		}
		if st := s.Minimize(x3, nil); st != engine.Satisfiable || s.Value(x3) != 4 {
			t.Fatalf("min(x3) = (%v, %d), want (Satisfiable, 4)", st, s.Value(x3))
		}

		// Hall overload: 3 vars in [1, 2] -> root UNSAT with 0 decisions.
		sOver := engine.NewSolver()
		a := sOver.NewIntVar(1, 2)
		b := sOver.NewIntVar(1, 2)
		c := sOver.NewIntVar(1, 2)
		if err := sOver.AddPropagator(NewAllDifferent([]engine.IntVar{a, b, c})); err != nil {
			t.Fatal(err)
		}
		if st := sOver.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("Hall overload status=%v, want Unsatisfiable", st)
		}
		if dec := sOver.Statistics().Decisions; dec != 0 {
			t.Fatalf("Hall overload decisions=%d, want 0", dec)
		}

		// Disjoint Hall intervals: m0, m1 saturate [0, 1] while {m2, m3, m4} overload [3, 4]
		// (gap at 2). The UNSAT core must exclude the irrelevant [0, 1] assumptions!
		sDisjoint := engine.NewSolver()
		d0 := sDisjoint.NewIntVar(0, 6)
		d1 := sDisjoint.NewIntVar(0, 6)
		d2 := sDisjoint.NewIntVar(0, 6)
		d3 := sDisjoint.NewIntVar(0, 6)
		d4 := sDisjoint.NewIntVar(0, 6)
		if err := sDisjoint.AddPropagator(NewAllDifferent([]engine.IntVar{d0, d1, d2, d3, d4})); err != nil {
			t.Fatal(err)
		}
		assumps := []engine.Predicate{
			d0.LE(1), d1.LE(1),
			d2.GE(3), d3.GE(3), d4.GE(3),
			d2.LE(4), d3.LE(4), d4.LE(4),
		}
		st, core := sDisjoint.SolveWithAssumptions(assumps)
		if st != engine.Unsatisfiable {
			t.Fatalf("disjoint overload status=%v, want Unsatisfiable", st)
		}
		for _, p := range core {
			if p == d0.LE(1) || p == d1.LE(1) {
				t.Fatalf("UNSAT core %v unnecessarily included disjoint assumption %v", core, p)
			}
		}

		// Adjacent Hall overload via simultaneous tightening (triggers reportHallConflict
		// shrinking [0, 3] down to minimal suffix [2, 3] of size 3):
		// g == 1 => m2<=3, m3<=3, m4<=3 while m0, m1 in [0, 1] and m2, m3, m4 >= 2.
		sAdj := engine.NewSolver()
		g := sAdj.NewBoolVar()
		m0 := sAdj.NewIntVar(0, 6)
		m1 := sAdj.NewIntVar(0, 6)
		m2 := sAdj.NewIntVar(0, 6)
		m3 := sAdj.NewIntVar(0, 6)
		m4 := sAdj.NewIntVar(0, 6)
		for _, mv := range []engine.IntVar{m2, m3, m4} {
			if err := AddHalfReifiedLE(sAdj, g.True(), mv, engine.ConstVar(3), 0); err != nil {
				t.Fatal(err)
			}
		}
		if err := sAdj.AddPropagator(NewAllDifferent([]engine.IntVar{m0, m1, m2, m3, m4})); err != nil {
			t.Fatal(err)
		}
		// Place m2..m4 >= 2 before m0..m1 <= 1 so m2..m4 >= 2 are decisions rather than
		// propagated from the [0, 1] Hall interval; then g=true forces m2..m4 <= 3
		// simultaneously and reportHallConflict must shrink [0, 3] down to [2, 3].
		adjAssumps := []engine.Predicate{m2.GE(2), m3.GE(2), m4.GE(2), m0.LE(1), m1.LE(1), g.True()}
		stAdj, coreAdj := sAdj.SolveWithAssumptions(adjAssumps)
		if stAdj != engine.Unsatisfiable {
			t.Fatalf("adjacent simultaneous overload status=%v, want Unsatisfiable", stAdj)
		}
		for _, p := range coreAdj {
			if p == m0.LE(1) || p == m1.LE(1) {
				t.Fatalf("simultaneous Hall overload core %v should shrink [0,3] to [2,3] without %v", coreAdj, p)
			}
		}

		// >16 variables exercising heapsort path inside AllDifferent.
		sBig := engine.NewSolver()
		const bigN = 20
		bigVars := make([]engine.IntVar, bigN)
		for i := range bigN {
			if i < 18 {
				bigVars[i] = sBig.NewIntVar(0, 17)
			} else {
				bigVars[i] = sBig.NewIntVar(0, 19)
			}
		}
		if err := sBig.AddPropagator(NewAllDifferent(bigVars)); err != nil {
			t.Fatal(err)
		}
		if st, _ := sBig.SolveWithAssumptions([]engine.Predicate{bigVars[18].LE(17)}); st != engine.Unsatisfiable {
			t.Fatalf("20-var Hall interval failed: status=%v, want Unsatisfiable", st)
		}
		if st := sBig.Solve(); st != engine.Satisfiable {
			t.Fatalf("20-var AllDifferent status=%v, want Satisfiable", st)
		}
	})

	t.Run("arbitrary huge domain width [0, 1e9]", func(t *testing.T) {
		s := engine.NewSolver()
		const mid = int32(500_000_000)
		x0 := s.NewIntVar(mid, mid+1)
		x1 := s.NewIntVar(mid, mid+1)
		x2 := s.NewIntVar(mid, 1_000_000_000)
		x3 := s.NewIntVar(0, mid+1)
		if err := s.AddPropagator(NewAllDifferent([]engine.IntVar{x0, x1, x2, x3})); err != nil {
			t.Fatal(err)
		}
		// x2 must be >= mid+2 and x3 must be <= mid-1 without allocating huge arrays!
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{x2.LE(mid + 1)}); st != engine.Unsatisfiable {
			t.Fatalf("huge domain lower Hall failed: status=%v", st)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{x3.GE(mid)}); st != engine.Unsatisfiable {
			t.Fatalf("huge domain upper Hall failed: status=%v", st)
		}
		if st := s.Solve(); st != engine.Satisfiable {
			t.Fatalf("huge domain solve status=%v, want Satisfiable", st)
		}
		vals := []int32{s.Value(x0), s.Value(x1), s.Value(x2), s.Value(x3)}
		for i := range vals {
			for j := i + 1; j < len(vals); j++ {
				if vals[i] == vals[j] {
					t.Fatalf("duplicate values in huge-domain solution: %v", vals)
				}
			}
		}
	})

	t.Run("N-Queens exact solution counts for both 1UIP and CPIP", func(t *testing.T) {
		wantCounts := map[int]int{4: 2, 5: 10, 6: 4, 7: 40}
		for n, want := range wantCounts {
			for _, useCPIP := range []bool{false, true} {
				opts := engine.DefaultOptions
				opts.UseCPIP = useCPIP
				s := engine.NewSolver(opts)
				q := make([]engine.IntVar, n)
				diag1 := make([]engine.IntVar, n)
				diag2 := make([]engine.IntVar, n)
				for i := range n {
					q[i] = s.NewIntVar(0, int32(n-1))
					diag1[i] = q[i].OffsetBy(int32(i))
					diag2[i] = q[i].OffsetBy(-int32(i))
				}
				if err := s.AddPropagator(NewAllDifferent(q)); err != nil {
					t.Fatal(err)
				}
				if err := s.AddPropagator(NewAllDifferent(diag1)); err != nil {
					t.Fatal(err)
				}
				if err := s.AddPropagator(NewAllDifferent(diag2)); err != nil {
					t.Fatal(err)
				}

				got := 0
				st := s.SolveAll(q, func(sol engine.Solution) bool {
					for i := range n {
						qi := sol.Value(q[i])
						for j := i + 1; j < n; j++ {
							qj := sol.Value(q[j])
							if qi == qj || qi+int32(i) == qj+int32(j) || qi-int32(i) == qj-int32(j) {
								t.Errorf("invalid %d-queens solution", n)
							}
						}
					}
					got++
					return true
				})
				if st != engine.Satisfiable || got != want {
					t.Fatalf("%d-queens (useCPIP=%v): status=%v got=%d want=%d", n, useCPIP, st, got, want)
				}
			}
		}
	})
}

func TestAllDifferentBruteForceOracle(t *testing.T) {
	rng := rand.New(rand.NewSource(303))

	for trial := range 25 {
		nVars := 4 + rng.Intn(2) // 4 or 5 vars
		lbs := make([]int32, nVars)
		ubs := make([]int32, nVars)
		scales := make([]int32, nVars)
		offsets := make([]int32, nVars)
		for i := range nVars {
			lbs[i] = int32(rng.Intn(4) - 1)
			ubs[i] = lbs[i] + int32(rng.Intn(4)+1)
			scales[i] = []int32{-1, 1}[rng.Intn(2)]
			offsets[i] = int32(rng.Intn(3) - 1)
		}
		hasConst := rng.Intn(3) == 0
		constVal := int32(rng.Intn(5) - 1)

		check := func(vals []int32) bool {
			seen := make(map[int32]bool, nVars+1)
			if hasConst {
				seen[constVal] = true
			}
			for i := range nVars {
				v := scales[i]*vals[i] + offsets[i]
				if seen[v] {
					return false
				}
				seen[v] = true
			}
			return true
		}

		want := 0
		assign := make([]int32, nVars)
		var dfs func(idx int)
		dfs = func(idx int) {
			if idx == nVars {
				if check(assign) {
					want++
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
			raw := make([]engine.IntVar, nVars)
			views := make([]engine.IntVar, 0, nVars+1)
			for i := range nVars {
				raw[i] = s.NewIntVar(lbs[i], ubs[i])
				views = append(views, raw[i].ScaleBy(scales[i]).OffsetBy(offsets[i]))
			}
			if hasConst {
				views = append(views, engine.ConstVar(constVal))
			}
			if err := s.AddPropagator(NewAllDifferent(views)); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}

			got := 0
			vals := make([]int32, nVars)
			st := s.SolveAll(raw, func(sol engine.Solution) bool {
				for i := range nVars {
					vals[i] = sol.Value(raw[i])
				}
				if !check(vals) {
					t.Errorf("trial %d (useCPIP=%v): invalid AllDifferent solution %v", trial, useCPIP, vals)
				}
				got++
				return true
			})
			if want == 0 {
				if st != engine.Unsatisfiable {
					t.Fatalf("trial %d (useCPIP=%v): status=%v, want Unsatisfiable", trial, useCPIP, st)
				}
			} else if st != engine.Satisfiable || got != want {
				t.Fatalf("trial %d (useCPIP=%v): status=%v got=%d want=%d", trial, useCPIP, st, got, want)
			}
		}
	}
}

func TestAllDifferentZeroAllocSortAndBuildRanks(t *testing.T) {
	// Exercise both small (insertion sort) and >16 (heapsort) paths with 0 allocations.
	for _, n := range []int{8, 24} {
		idx := make([]int, n)
		keys := make([]int64, n)
		for i := range n {
			keys[i] = int64((i*7 + 3) % n)
		}
		allocs := testing.AllocsPerRun(50, func() {
			for i := range n {
				idx[i] = i
			}
			sortIndicesAsc(idx, keys)
			slices.Reverse(idx)
		})
		if allocs != 0 {
			t.Fatalf("n=%d sortIndices allocated %.1f times/run, want 0", n, allocs)
		}
	}
}

func TestAllDifferentDuplicateSharedBasisAndBridgedHall(t *testing.T) {
	// 1. Duplicate identical view [x, x] on [0, MaxVal] -> root UNSAT with 0 decisions.
	sDup := engine.NewSolver()
	xDup := sDup.NewIntVar(0, engine.MaxVal)
	if err := sDup.AddPropagator(NewAllDifferent([]engine.IntVar{xDup, xDup})); err != nil {
		t.Fatal(err)
	}
	if st := sDup.Solve(); st != engine.Unsatisfiable {
		t.Fatalf("duplicate [x, x] status = %v, want Unsatisfiable", st)
	}
	if d := sDup.Statistics().Decisions; d != 0 {
		t.Fatalf("expected 0 decisions for duplicate [x, x], got %d", d)
	}

	// 2. Shared-DomainID cascade: [y, x+1, x, z] with y=5, x in [5,6], z in [6,7].
	// Removing 5 from x forces x=6 and simultaneously assigns sibling x+1=7,
	// which MUST cascade in the same FC pass to remove 7 from z -> z=6 -> CONFLICT with x=6!
	sShared := engine.NewSolver()
	y := sShared.NewIntVar(5, 5)
	x := sShared.NewIntVar(5, 6)
	z := sShared.NewIntVar(6, 7)
	if err := sShared.AddPropagator(NewAllDifferent([]engine.IntVar{y, x.OffsetBy(1), x, z})); err != nil {
		t.Fatal(err)
	}
	if st := sShared.Solve(); st != engine.Unsatisfiable {
		t.Fatalf("shared-DomainID cascade status = %v, want Unsatisfiable", st)
	}
	if d := sShared.Statistics().Decisions; d != 0 {
		t.Fatalf("expected 0 decisions on shared-DomainID cascade, got %d", d)
	}

	// 3. Bridged adjacent Hall intervals: {a,b} in [1,2], {c,d} in [4,5], e in [1,5]
	// form a Hall interval of size 5 over [1,5], pruning f in [1,7] to >= 6 at root!
	sBridge := engine.NewSolver()
	a := sBridge.NewIntVar(1, 2)
	b := sBridge.NewIntVar(1, 2)
	c := sBridge.NewIntVar(4, 5)
	d := sBridge.NewIntVar(4, 5)
	e := sBridge.NewIntVar(1, 5)
	f := sBridge.NewIntVar(1, 7)
	if err := sBridge.AddPropagator(NewAllDifferent([]engine.IntVar{a, b, c, d, e, f})); err != nil {
		t.Fatal(err)
	}
	if st := sBridge.Minimize(f, nil); st != engine.Satisfiable || sBridge.Value(f) != 6 {
		t.Fatalf("bridged Hall interval: status=%v min(f)=%d, want SAT 6", st, sBridge.Value(f))
	}

	// 4. AllDifferent with |Scale| > 1 views verified against brute-force oracle.
	for _, useCPIP := range []bool{false, true} {
		opts := engine.DefaultOptions
		opts.UseCPIP = useCPIP
		s := engine.NewSolver(opts)
		u0 := s.NewIntVar(0, 3)
		u1 := s.NewIntVar(0, 3)
		u2 := s.NewIntVar(0, 3)
		views := []engine.IntVar{u0.ScaleBy(2), u1.ScaleBy(2), u2.ScaleBy(2).OffsetBy(-2)}
		if err := s.AddPropagator(NewAllDifferent(views)); err != nil {
			t.Fatal(err)
		}

		wantCount := 0
		for v0 := int32(0); v0 <= 3; v0++ {
			for v1 := int32(0); v1 <= 3; v1++ {
				for v2 := int32(0); v2 <= 3; v2++ {
					a0, a1, a2 := 2*v0, 2*v1, 2*v2-2
					if a0 != a1 && a0 != a2 && a1 != a2 {
						wantCount++
					}
				}
			}
		}

		gotCount := 0
		s.SolveAll([]engine.IntVar{u0, u1, u2}, func(sol engine.Solution) bool {
			gotCount++
			a0, a1, a2 := sol.Value(views[0]), sol.Value(views[1]), sol.Value(views[2])
			if a0 == a1 || a0 == a2 || a1 == a2 {
				t.Fatalf("useCPIP=%v invalid scaled AllDiff solution: (%d, %d, %d)", useCPIP, a0, a1, a2)
			}
			return true
		})
		if gotCount != wantCount {
			t.Fatalf("useCPIP=%v scaled AllDiff count = %d, want %d", useCPIP, gotCount, wantCount)
		}
	}
}
