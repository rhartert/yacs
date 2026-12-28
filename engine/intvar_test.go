package engine

import (
	"math"
	"testing"
)

func TestFloorAndCeilDiv64(t *testing.T) {
	for b := int64(1); b <= 9; b++ {
		for a := int64(-35); a <= 35; a++ {
			f := int64(floorDiv64(a, b))
			if f*b > a || (f+1)*b <= a {
				t.Fatalf("floorDiv64(%d, %d) = %d violates f*b <= a < (f+1)*b", a, b, f)
			}

			c := int64(ceilDiv64(a, b))
			if (c-1)*b >= a || c*b < a {
				t.Fatalf("ceilDiv64(%d, %d) = %d violates (c-1)*b < a <= c*b", a, b, c)
			}

			// Key identity used by negation: ceil(a/b) - 1 == floor((a-1)/b).
			if c-1 != int64(floorDiv64(a-1, b)) {
				t.Fatalf("identity ceil(%d/%d)-1 == floor(%d/%d) failed", a, b, a-1, b)
			}
		}
	}

	// Large int64 numerator exceeding int32 range before division.
	if got := floorDiv64(-3_000_000_001, 3); got != -1_000_000_001 {
		t.Fatalf("floorDiv64(-3e9-1, 3) = %d, want -1000000001", got)
	}
	if got := ceilDiv64(3_000_000_001, 3); got != 1_000_000_001 {
		t.Fatalf("ceilDiv64(3e9+1, 3) = %d, want 1000000001", got)
	}
}

func TestIntVarAffineTransforms(t *testing.T) {
	x := NewIntVar(3)
	if x.IsConst() || x.ID != 3 || x.Scale != 1 || x.Offset != 0 {
		t.Fatalf("unexpected NewIntVar: %+v", x)
	}

	// 2*(x + 4) - 3 = 2x + 5
	y := x.OffsetBy(4).ScaleBy(2).OffsetBy(-3)
	if y.ID != 3 || y.Scale != 2 || y.Offset != 5 {
		t.Fatalf("unexpected transform result: %+v", y)
	}

	neg := y.Negate()
	if neg.ID != 3 || neg.Scale != -2 || neg.Offset != -5 {
		t.Fatalf("unexpected Negate result: %+v", neg)
	}

	zero := y.ScaleBy(0)
	if !zero.IsConst() || zero.Offset != 0 || zero.ID != NoDomain {
		t.Fatalf("ScaleBy(0) = %+v, want ConstVar(0)", zero)
	}

	c := ConstVar(7).OffsetBy(3).ScaleBy(-2)
	if !c.IsConst() || c.Offset != -20 {
		t.Fatalf("constant arithmetic gave %+v, want -20", c)
	}
}

func TestIntVarPredicateBuildersAgainstBruteForce(t *testing.T) {
	evalPred := func(p Predicate, x int32) bool {
		if p.IsTrueConst() {
			return true
		}
		if p.IsFalseConst() {
			return false
		}
		v := p.Value()
		switch p.Kind() {
		case PredGE:
			return x >= v
		case PredLE:
			return x <= v
		case PredEQ:
			return x == v
		default:
			return x != v
		}
	}

	scales := []int32{-5, -3, -2, -1, 1, 2, 3, 5}
	offsets := []int32{-7, -1, 0, 2, 6}
	id := DomainID(4)

	for _, s := range scales {
		for _, o := range offsets {
			v := IntVar{ID: id, Scale: s, Offset: o}
			for target := int32(-25); target <= 25; target++ {
				pGE := v.GE(target)
				pLE := v.LE(target)
				pEQ := v.EQ(target)
				pNE := v.NE(target)

				if pGE.Not() != v.LE(target-1) {
					t.Fatalf("v=%+v target=%d: GE.Not()=%v != LE(t-1)=%v", v, target, pGE.Not(), v.LE(target-1))
				}
				if pEQ.Not() != pNE {
					t.Fatalf("v=%+v target=%d: EQ.Not()=%v != NE=%v", v, target, pEQ.Not(), pNE)
				}

				for x := int32(-20); x <= 20; x++ {
					val := s*x + o
					if evalPred(pGE, x) != (val >= target) {
						t.Fatalf("GE mismatch for %d*%d+%d >= %d: pred=%v", s, x, o, target, pGE)
					}
					if evalPred(pLE, x) != (val <= target) {
						t.Fatalf("LE mismatch for %d*%d+%d <= %d: pred=%v", s, x, o, target, pLE)
					}
					if evalPred(pEQ, x) != (val == target) {
						t.Fatalf("EQ mismatch for %d*%d+%d == %d: pred=%v", s, x, o, target, pEQ)
					}
					if evalPred(pNE, x) != (val != target) {
						t.Fatalf("NE mismatch for %d*%d+%d != %d: pred=%v", s, x, o, target, pNE)
					}
				}
			}
		}
	}
}

func TestIntVarConstAndOverflowClamping(t *testing.T) {
	c := ConstVar(10)
	if c.GE(10) != TruePredicate || c.GE(11) != FalsePredicate {
		t.Fatalf("ConstVar GE broken")
	}
	if c.LE(10) != TruePredicate || c.LE(9) != FalsePredicate {
		t.Fatalf("ConstVar LE broken")
	}
	if c.EQ(10) != TruePredicate || c.EQ(9) != FalsePredicate {
		t.Fatalf("ConstVar EQ broken")
	}
	if c.NE(10) != FalsePredicate || c.NE(9) != TruePredicate {
		t.Fatalf("ConstVar NE broken")
	}

	// Huge positive offset with extreme negative target overflows int32 difference
	// and must safely clamp to a constant predicate rather than wrapping.
	shifted := NewIntVar(0).OffsetBy(MaxVal)
	if shifted.GE(math.MinInt32) != TruePredicate {
		t.Fatalf("expected TruePredicate for huge lower overflow, got %v", shifted.GE(math.MinInt32))
	}
	if shifted.LE(math.MinInt32) != FalsePredicate {
		t.Fatalf("expected FalsePredicate for huge lower overflow, got %v", shifted.LE(math.MinInt32))
	}
	if shifted.EQ(math.MinInt32) != FalsePredicate {
		t.Fatalf("expected FalsePredicate for out-of-range EQ, got %v", shifted.EQ(math.MinInt32))
	}

	negShifted := NewIntVar(0).OffsetBy(-MaxVal)
	if negShifted.GE(math.MaxInt32) != FalsePredicate {
		t.Fatalf("expected FalsePredicate for huge upper overflow, got %v", negShifted.GE(math.MaxInt32))
	}
	if negShifted.LE(math.MaxInt32) != TruePredicate {
		t.Fatalf("expected TruePredicate for huge upper overflow, got %v", negShifted.LE(math.MaxInt32))
	}

	// Extreme int32 boundary checks: GE(t).Not() == LE(t-1) must hold and neither
	// predicate nor its negation may collide with PredicateTracker sentinels.
	tr := NewTrail()
	pt := NewPredicateTracker(tr)
	pt.AddVariable()
	views := []IntVar{
		NewIntVar(0),
		NewIntVar(0).Negate(),
		NewIntVar(0).ScaleBy(2).OffsetBy(3),
		NewIntVar(0).ScaleBy(-2).OffsetBy(-3),
	}
	targets := []int32{math.MinInt32 + 1, math.MinInt32 + 2, math.MaxInt32 - 1, math.MaxInt32}
	for _, v := range views {
		for _, target := range targets {
			ge := v.GE(target)
			lePrev := v.LE(target - 1)
			if ge.Not() != lePrev {
				t.Fatalf("v=%+v target=%d: GE.Not()=%v != LE(t-1)=%v", v, target, ge.Not(), lePrev)
			}
			for _, p := range []Predicate{ge, ge.Not(), v.LE(target), v.LE(target).Not(), v.EQ(target), v.NE(target)} {
				// Must never panic on sentinel collision.
				pt.Track(p, MinVal, MaxVal)
			}
		}
	}
}

func TestBoolVar(t *testing.T) {
	b := NewBoolVar(5)
	if b.True() != PredLowerBound(5, 1) {
		t.Fatalf("True() = %v", b.True())
	}
	if b.False() != PredUpperBound(5, 0) {
		t.Fatalf("False() = %v", b.False())
	}
	if b.True().Not() != b.False() {
		t.Fatalf("BoolVar True().Not() != False()")
	}
	if iv := b.IntVar(); iv != NewIntVar(5) {
		t.Fatalf("IntVar() = %+v", iv)
	}
}
