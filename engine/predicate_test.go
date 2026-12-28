package engine

import (
	"math"
	"testing"
)

func TestPredicatePackingAndUnpacking(t *testing.T) {
	domains := []DomainID{0, 1, 42, 1_000_000, falseDomain - 1}
	kinds := []PredicateKind{PredGE, PredLE, PredEQ, PredNE}
	values := []int32{MinVal, -1_000, -1, 0, 1, 1_000, MaxVal, math.MinInt32, math.MaxInt32}

	for _, dom := range domains {
		for _, kind := range kinds {
			for _, val := range values {
				p := NewPredicate(dom, kind, val)
				if p.Domain() != dom {
					t.Fatalf("Domain() = %d, want %d", p.Domain(), dom)
				}
				if p.Kind() != kind {
					t.Fatalf("Kind() = %v, want %v", p.Kind(), kind)
				}
				if p.Value() != val {
					t.Fatalf("Value() = %d, want %d", p.Value(), val)
				}
				if p.IsConst() || p.IsTrueConst() || p.IsFalseConst() {
					t.Fatalf("variable predicate %v falsely reported as const", p)
				}
			}
		}
	}
}

func TestPredicateConstructorsAndNegation(t *testing.T) {
	id := DomainID(7)
	vals := []int32{MinVal, -100, -1, 0, 1, 100, MaxVal}

	for _, v := range vals {
		ge := PredLowerBound(id, v)
		le := PredUpperBound(id, v)
		eq := PredEqual(id, v)
		ne := PredNotEqual(id, v)

		if ge.Not() != PredUpperBound(id, v-1) {
			t.Fatalf("%v.Not() = %v, want [x7 <= %d]", ge, ge.Not(), v-1)
		}
		if le.Not() != PredLowerBound(id, v+1) {
			t.Fatalf("%v.Not() = %v, want [x7 >= %d]", le, le.Not(), v+1)
		}
		if eq.Not() != ne {
			t.Fatalf("%v.Not() = %v, want %v", eq, eq.Not(), ne)
		}
		if ne.Not() != eq {
			t.Fatalf("%v.Not() = %v, want %v", ne, ne.Not(), eq)
		}

		for _, p := range []Predicate{ge, le, eq, ne} {
			if p.Not().Not() != p {
				t.Fatalf("involution failed for %v: got %v", p, p.Not().Not())
			}
		}
	}
}

func TestPredicateSentinelsAndStrings(t *testing.T) {
	if !TruePredicate.IsTrueConst() || !TruePredicate.IsConst() || TruePredicate.IsFalseConst() {
		t.Fatalf("unexpected sentinel flags for TruePredicate")
	}
	if !FalsePredicate.IsFalseConst() || !FalsePredicate.IsConst() || FalsePredicate.IsTrueConst() {
		t.Fatalf("unexpected sentinel flags for FalsePredicate")
	}
	if NoPredicate.IsConst() || NoPredicate.Domain() != NoDomain {
		t.Fatalf("unexpected sentinel flags for NoPredicate")
	}
	if TruePredicate.Not() != FalsePredicate || FalsePredicate.Not() != TruePredicate {
		t.Fatalf("constant negation broken")
	}
	if NoPredicate.Not() != NoPredicate {
		t.Fatalf("NoPredicate.Not() = %v, want NoPredicate", NoPredicate.Not())
	}

	cases := []struct {
		p    Predicate
		want string
	}{
		{TruePredicate, "true"},
		{FalsePredicate, "false"},
		{NoPredicate, "<none>"},
		{PredLowerBound(0, 5), "[x0 >= 5]"},
		{PredUpperBound(2, -3), "[x2 <= -3]"},
		{PredEqual(10, 0), "[x10 == 0]"},
		{PredNotEqual(3, 9), "[x3 != 9]"},
	}
	for _, tc := range cases {
		if got := tc.p.String(); got != tc.want {
			t.Errorf("String(%v) = %q, want %q", tc.p, got, tc.want)
		}
	}

	if TruthTrue.Not() != TruthFalse || TruthFalse.Not() != TruthTrue || TruthUnknown.Not() != TruthUnknown {
		t.Fatalf("TruthValue.Not broken")
	}
	if TruthTrue.String() != "true" || TruthFalse.String() != "false" || TruthUnknown.String() != "unknown" {
		t.Fatalf("TruthValue.String broken")
	}
	if PredicateKind(99).String() != "?" {
		t.Fatalf("unknown PredicateKind.String() = %q", PredicateKind(99).String())
	}
}
