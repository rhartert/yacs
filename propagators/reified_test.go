package propagators

import (
	"math/rand"
	"testing"

	"github.com/rhartert/yacs/engine"
)

func TestReifiedEQDirectPropagationAndHoles(t *testing.T) {
	t.Run("interior hole falsifies b when opposite var assigned", func(t *testing.T) {
		s := engine.NewSolver()
		b := s.NewBoolVar()
		x := s.NewIntVar(0, 6)
		y := s.NewIntVar(0, 6)

		// b <=> (x == y + 1)
		if err := AddReifiedEQ(s, b, x, y, 1); err != nil {
			t.Fatal(err)
		}
		// Fix x == 4 and remove 3 from y (interior hole): b must become false!
		if !s.PostRoot(x.EQ(4)) || !s.PostRoot(y.NE(3)) {
			t.Fatal("unexpected root UNSAT")
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{b.True()}); st != engine.Unsatisfiable {
			t.Fatalf("b.True() with hole at y!=3 status=%v, want Unsatisfiable", st)
		}
		if st := s.Solve(); st != engine.Satisfiable || s.BoolValue(b) {
			t.Fatalf("expected SAT with b=false, got status=%v b=%v", st, s.BoolValue(b))
		}

		// Symmetric: fix y == 2 and remove 3 from x (interior hole): b must become false!
		sSym := engine.NewSolver()
		bSym := sSym.NewBoolVar()
		xSym := sSym.NewIntVar(0, 6)
		ySym := sSym.NewIntVar(0, 6)
		if err := AddReifiedEQ(sSym, bSym, xSym, ySym, 1); err != nil {
			t.Fatal(err)
		}
		if !sSym.PostRoot(ySym.EQ(2)) || !sSym.PostRoot(xSym.NE(3)) {
			t.Fatal("unexpected root UNSAT")
		}
		if st, _ := sSym.SolveWithAssumptions([]engine.Predicate{bSym.True()}); st != engine.Unsatisfiable {
			t.Fatalf("symmetric b.True() with hole at x!=3 status=%v, want Unsatisfiable", st)
		}

		// Constant operand: b <=> (x == ConstVar(3) + 1) => b <=> (x == 4).
		sConst := engine.NewSolver()
		bConst := sConst.NewBoolVar()
		xConst := sConst.NewIntVar(0, 6)
		if err := AddReifiedEQ(sConst, bConst, xConst, engine.ConstVar(3), 1); err != nil {
			t.Fatal(err)
		}
		if st, _ := sConst.SolveWithAssumptions([]engine.Predicate{bConst.True(), xConst.NE(4)}); st != engine.Unsatisfiable {
			t.Fatalf("const ReifiedEQ b=true x!=4 status=%v, want Unsatisfiable", st)
		}
	})

	t.Run("same affine view collapses b at root", func(t *testing.T) {
		s1 := engine.NewSolver()
		b1 := s1.NewBoolVar()
		x1 := s1.NewIntVar(0, 5)
		// b1 <=> (x1 + 2 == x1 + 2) -> always true.
		if err := AddReifiedEQ(s1, b1, x1.OffsetBy(2), x1, 2); err != nil {
			t.Fatal(err)
		}
		if st, _ := s1.SolveWithAssumptions([]engine.Predicate{b1.False()}); st != engine.Unsatisfiable {
			t.Fatalf("tautological ReifiedEQ with b=false status=%v, want Unsatisfiable", st)
		}

		s2 := engine.NewSolver()
		b2 := s2.NewBoolVar()
		x2 := s2.NewIntVar(0, 5)
		// b2 <=> (x2 + 1 == x2 + 2) -> always false.
		if err := AddReifiedEQ(s2, b2, x2.OffsetBy(1), x2, 2); err != nil {
			t.Fatal(err)
		}
		if st, _ := s2.SolveWithAssumptions([]engine.Predicate{b2.True()}); st != engine.Unsatisfiable {
			t.Fatalf("contradictory ReifiedEQ with b=true status=%v, want Unsatisfiable", st)
		}
	})

	t.Run("non-unit scale parity mismatch", func(t *testing.T) {
		s := engine.NewSolver()
		b := s.NewBoolVar()
		u := s.NewIntVar(0, 4)
		v := s.NewIntVar(0, 4)
		// b <=> (2*u == 2*v + 1): never equal!
		if err := AddReifiedEQ(s, b, u.ScaleBy(2), v.ScaleBy(2), 1); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{b.True()}); st != engine.Unsatisfiable {
			t.Fatalf("even == odd with b=true status=%v, want Unsatisfiable", st)
		}
	})

	t.Run("lifted disjoint interval explanation", func(t *testing.T) {
		s := engine.NewSolver()
		b := s.NewBoolVar()
		x := s.NewIntVar(0, 20)
		y := s.NewIntVar(0, 20)
		// b <=> (x == y + 2)
		if err := AddReifiedEQ(s, b, x, y, 2); err != nil {
			t.Fatal(err)
		}
		// Assume b=true, x<=4, y>=10 -> conflict with lifted midpoint split.
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{b.True(), x.LE(4), y.GE(10)}); st != engine.Unsatisfiable {
			t.Fatalf("disjoint b=true status=%v, want Unsatisfiable", st)
		}
		// Assume b=true, x>=15, y<=5 -> conflict in opposite direction.
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{b.True(), x.GE(15), y.LE(5)}); st != engine.Unsatisfiable {
			t.Fatalf("reverse disjoint b=true status=%v, want Unsatisfiable", st)
		}
	})
}

func TestReifiedLEAndHalfReifiedLEBruteForceOracle(t *testing.T) {
	rng := rand.New(rand.NewSource(101))

	for trial := range 20 {
		xLB, xUB := int32(rng.Intn(4)-2), int32(rng.Intn(4)+2)
		yLB, yUB := int32(rng.Intn(4)-2), int32(rng.Intn(4)+2)
		xScale := []int32{-2, -1, 1, 2}[rng.Intn(4)]
		yScale := []int32{-2, -1, 1, 2}[rng.Intn(4)]
		xOff := int32(rng.Intn(5) - 2)
		yOff := int32(rng.Intn(5) - 2)
		off1 := int32(rng.Intn(9) - 4)
		off2 := int32(rng.Intn(9) - 4)

		check := func(b1, b2 bool, xv, yv int32) bool {
			ax := xScale*xv + xOff
			ay := yScale*yv + yOff
			if b1 != (ax <= ay+off1) {
				return false
			}
			if b2 && ax > ay+off2 {
				return false
			}
			return true
		}

		want := 0
		for _, b1 := range []bool{false, true} {
			for _, b2 := range []bool{false, true} {
				for xv := xLB; xv <= xUB; xv++ {
					for yv := yLB; yv <= yUB; yv++ {
						if check(b1, b2, xv, yv) {
							want++
						}
					}
				}
			}
		}

		for _, useCPIP := range []bool{false, true} {
			opts := engine.DefaultOptions
			opts.UseCPIP = useCPIP
			s := engine.NewSolver(opts)
			b1 := s.NewBoolVar()
			b2 := s.NewBoolVar()
			x := s.NewIntVar(xLB, xUB)
			y := s.NewIntVar(yLB, yUB)
			ax := x.ScaleBy(xScale).OffsetBy(xOff)
			ay := y.ScaleBy(yScale).OffsetBy(yOff)

			if err := AddReifiedLE(s, b1, ax, ay, off1); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}
			if err := AddHalfReifiedLE(s, b2.True(), ax, ay, off2); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}

			got := 0
			vars := []engine.IntVar{b1.IntVar(), b2.IntVar(), x, y}
			status := s.SolveAll(vars, func(sol engine.Solution) bool {
				if !check(sol.BoolValue(b1), sol.BoolValue(b2), sol.Value(x), sol.Value(y)) {
					t.Errorf("trial %d (useCPIP=%v): invalid solution", trial, useCPIP)
				}
				got++
				return true
			})
			if status != engine.Satisfiable || got != want {
				t.Fatalf("trial %d (useCPIP=%v): status=%v got=%d want=%d", trial, useCPIP, status, got, want)
			}
		}
	}
}

func TestReifiedEQAndBoolHelpersBruteForceOracle(t *testing.T) {
	rng := rand.New(rand.NewSource(202))

	for trial := range 20 {
		xLB, xUB := int32(-1), int32(3)
		yLB, yUB := int32(-1), int32(3)
		zLB, zUB := int32(-1), int32(3)
		xScale := []int32{-2, -1, 1, 2}[rng.Intn(4)]
		yScale := []int32{-2, -1, 1, 2}[rng.Intn(4)]
		off1 := int32(rng.Intn(7) - 3)
		off2 := int32(rng.Intn(7) - 3)

		// Model:
		// bEQ1 <=> (xScale*x == yScale*y + off1)
		// bEQ2 <=> (y == z + off2)
		// bAnd <=> (bEQ1 ∧ (z >= 1))
		// bOr  <=> (bEQ2 ∨ (x <= 0))
		// Clause: (bAnd ∨ bOr ∨ (y >= 2))
		check := func(xv, yv, zv int32, bEQ1, bEQ2, bAnd, bOr bool) bool {
			if bEQ1 != (xScale*xv == yScale*yv+off1) {
				return false
			}
			if bEQ2 != (yv == zv+off2) {
				return false
			}
			if bAnd != (bEQ1 && zv >= 1) {
				return false
			}
			if bOr != (bEQ2 || xv <= 0) {
				return false
			}
			return bAnd || bOr || yv >= 2
		}

		want := 0
		for xv := xLB; xv <= xUB; xv++ {
			for yv := yLB; yv <= yUB; yv++ {
				for zv := zLB; zv <= zUB; zv++ {
					bEQ1 := xScale*xv == yScale*yv+off1
					bEQ2 := yv == zv+off2
					bAnd := bEQ1 && zv >= 1
					bOr := bEQ2 || xv <= 0
					if check(xv, yv, zv, bEQ1, bEQ2, bAnd, bOr) {
						want++
					}
				}
			}
		}

		for _, useCPIP := range []bool{false, true} {
			opts := engine.DefaultOptions
			opts.UseCPIP = useCPIP
			s := engine.NewSolver(opts)
			x := s.NewIntVar(xLB, xUB)
			y := s.NewIntVar(yLB, yUB)
			z := s.NewIntVar(zLB, zUB)
			bEQ1 := s.NewBoolVar()
			bEQ2 := s.NewBoolVar()
			bAnd := s.NewBoolVar()
			bOr := s.NewBoolVar()

			if err := AddReifiedEQ(s, bEQ1, x.ScaleBy(xScale), y.ScaleBy(yScale), off1); err != nil {
				t.Fatal(err)
			}
			if err := AddReifiedEQ(s, bEQ2, y, z, off2); err != nil {
				t.Fatal(err)
			}
			AddBoolAnd(s, bAnd, bEQ1.True(), z.GE(1))
			AddBoolOr(s, bOr, bEQ2.True(), x.LE(0))
			AddClause(s, bAnd.True(), bOr.True(), y.GE(2))

			vars := []engine.IntVar{x, y, z, bEQ1.IntVar(), bEQ2.IntVar(), bAnd.IntVar(), bOr.IntVar()}
			got := 0
			status := s.SolveAll(vars, func(sol engine.Solution) bool {
				if !check(
					sol.Value(x), sol.Value(y), sol.Value(z),
					sol.BoolValue(bEQ1), sol.BoolValue(bEQ2),
					sol.BoolValue(bAnd), sol.BoolValue(bOr),
				) {
					t.Errorf("trial %d (useCPIP=%v): invalid solution", trial, useCPIP)
				}
				got++
				return true
			})
			if want == 0 {
				if status != engine.Unsatisfiable {
					t.Fatalf("trial %d (useCPIP=%v): status=%v, want Unsatisfiable", trial, useCPIP, status)
				}
			} else if status != engine.Satisfiable || got != want {
				t.Fatalf("trial %d (useCPIP=%v): status=%v got=%d want=%d", trial, useCPIP, status, got, want)
			}
		}
	}
}

func TestBoolHelpersEmptyEdgeCases(t *testing.T) {
	// Empty AddBoolAnd -> b == true.
	s1 := engine.NewSolver()
	b1 := s1.NewBoolVar()
	if !AddBoolAnd(s1, b1) {
		t.Fatal("empty AddBoolAnd should be SAT")
	}
	if st := s1.Solve(); st != engine.Satisfiable || !s1.BoolValue(b1) {
		t.Fatalf("empty AddBoolAnd: status=%v b=%v, want SAT true", st, s1.BoolValue(b1))
	}

	// Empty AddBoolOr -> b == false.
	s2 := engine.NewSolver()
	b2 := s2.NewBoolVar()
	if !AddBoolOr(s2, b2) {
		t.Fatal("empty AddBoolOr should be SAT")
	}
	if st := s2.Solve(); st != engine.Satisfiable || s2.BoolValue(b2) {
		t.Fatalf("empty AddBoolOr: status=%v b=%v, want SAT false", st, s2.BoolValue(b2))
	}

	// Empty AddClause -> root UNSAT.
	s3 := engine.NewSolver()
	if AddClause(s3) {
		t.Fatal("empty AddClause should return false (UNSAT)")
	}
	if st := s3.Solve(); st != engine.Unsatisfiable {
		t.Fatalf("empty AddClause status=%v, want Unsatisfiable", st)
	}
}

func TestReifiedEQSharedDomainDifferentScales(t *testing.T) {
	// Test b <=> (2*u == u + 3) (holds iff u == 3) and b <=> (u == -u) (holds iff u == 0).
	cases := []struct {
		name     string
		build    func(u engine.IntVar) (x, y engine.IntVar, off int32)
		expected func(u int32) bool
	}{
		{
			name:     "2u == u + 3",
			build:    func(u engine.IntVar) (engine.IntVar, engine.IntVar, int32) { return u.ScaleBy(2), u, 3 },
			expected: func(u int32) bool { return 2*u == u+3 },
		},
		{
			name:     "u == -u",
			build:    func(u engine.IntVar) (engine.IntVar, engine.IntVar, int32) { return u, u.Negate(), 0 },
			expected: func(u int32) bool { return u == -u },
		},
	}

	for _, tc := range cases {
		for _, useCPIP := range []bool{false, true} {
			opts := engine.DefaultOptions
			opts.UseCPIP = useCPIP
			s := engine.NewSolver(opts)
			b := s.NewBoolVar()
			u := s.NewIntVar(-3, 5)
			x, y, off := tc.build(u)
			if err := AddReifiedEQ(s, b, x, y, off); err != nil {
				t.Fatal(err)
			}

			gotCount := 0
			s.SolveAll([]engine.IntVar{b.IntVar(), u}, func(sol engine.Solution) bool {
				gotCount++
				uv := sol.Value(u)
				bv := sol.BoolValue(b)
				if bv != tc.expected(uv) {
					t.Fatalf("%s useCPIP=%v invalid solution: u=%d b=%v", tc.name, useCPIP, uv, bv)
				}
				return true
			})
			// Exactly one valid b for each of the 9 values of u in [-3, 5].
			if gotCount != 9 {
				t.Fatalf("%s useCPIP=%v count=%d, want 9", tc.name, useCPIP, gotCount)
			}
		}
	}
}
