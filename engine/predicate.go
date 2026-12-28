// Package engine implements the core CP-native CDCL (Lazy Clause Generation)
// state, propagation, conflict analysis, and search machinery for YACS.
package engine

import "fmt"

const (
	// MinVal is the smallest supported integer domain value.
	MinVal int32 = -1_000_000_000
	// MaxVal is the largest supported integer domain value.
	MaxVal int32 = 1_000_000_000
)

// DomainID uniquely identifies an integer variable domain in Assignments.
// Valid variable IDs occupy the 30-bit range [0, falseDomain).
type DomainID uint32

const (
	// NoDomain represents the absence of a variable domain (e.g., constants).
	NoDomain DomainID = 0x3FFFFFFF
	// trueDomain and falseDomain are reserved sentinel IDs encoding tautology
	// and contradiction predicates without branching on a separate tag bit.
	trueDomain  DomainID = 0x3FFFFFFE
	falseDomain DomainID = 0x3FFFFFFD
)

// PredicateKind identifies the atomic comparison operator of a Predicate.
type PredicateKind uint8

const (
	PredGE PredicateKind = 0 // x >= v
	PredLE PredicateKind = 1 // x <= v
	PredEQ PredicateKind = 2 // x == v
	PredNE PredicateKind = 3 // x != v
)

// String returns the comparison operator symbol for k.
func (k PredicateKind) String() string {
	switch k {
	case PredGE:
		return ">="
	case PredLE:
		return "<="
	case PredEQ:
		return "=="
	case PredNE:
		return "!="
	default:
		return "?"
	}
}

// TruthValue represents the three-valued evaluation of a Predicate under the
// current partial assignment.
type TruthValue int8

const (
	TruthUnknown TruthValue = 0
	TruthTrue    TruthValue = 1
	TruthFalse   TruthValue = -1
)

// Not returns the logical negation of t (TruthUnknown stays TruthUnknown).
func (t TruthValue) Not() TruthValue {
	return -t
}

// String returns the canonical name of t.
func (t TruthValue) String() string {
	switch t {
	case TruthTrue:
		return "true"
	case TruthFalse:
		return "false"
	default:
		return "unknown"
	}
}

const (
	kindShift   = 32
	domainShift = 34
	kindMask    = 0x3
	domainMask  = 0x3FFFFFFF
)

// Predicate is an 8-byte atomic constraint over a single domain variable:
// [x >= v], [x <= v], [x == v], or [x != v], or a constant sentinel.
//
// Bit layout:
//
//	[0..31]  uint32(value) (two's complement int32)
//	[32..33] PredicateKind
//	[34..63] DomainID (30 bits)
type Predicate uint64

const (
	// NoPredicate is the invalid/unset predicate sentinel.
	NoPredicate Predicate = Predicate(uint64(NoDomain) << domainShift)
	// TruePredicate represents a logically tautological predicate.
	TruePredicate Predicate = Predicate(uint64(trueDomain) << domainShift)
	// FalsePredicate represents a logically contradictory predicate.
	FalsePredicate Predicate = Predicate(uint64(falseDomain) << domainShift)
)

// NewPredicate packs a domain ID, comparison kind, and int32 value into a Predicate.
func NewPredicate(id DomainID, kind PredicateKind, val int32) Predicate {
	return Predicate(
		uint64(uint32(val)) |
			(uint64(kind&kindMask) << kindShift) |
			(uint64(id&domainMask) << domainShift),
	)
}

// PredLowerBound constructs the predicate [x >= val].
func PredLowerBound(id DomainID, val int32) Predicate {
	return NewPredicate(id, PredGE, val)
}

// PredUpperBound constructs the predicate [x <= val].
func PredUpperBound(id DomainID, val int32) Predicate {
	return NewPredicate(id, PredLE, val)
}

// PredEqual constructs the predicate [x == val].
func PredEqual(id DomainID, val int32) Predicate {
	return NewPredicate(id, PredEQ, val)
}

// PredNotEqual constructs the predicate [x != val].
func PredNotEqual(id DomainID, val int32) Predicate {
	return NewPredicate(id, PredNE, val)
}

// Domain returns the DomainID referenced by p.
func (p Predicate) Domain() DomainID {
	return DomainID(p >> domainShift)
}

// Kind returns the comparison kind of p.
func (p Predicate) Kind() PredicateKind {
	return PredicateKind((p >> kindShift) & kindMask)
}

// Value returns the int32 threshold value of p.
func (p Predicate) Value() int32 {
	return int32(uint32(p))
}

// IsTrueConst reports whether p is TruePredicate.
func (p Predicate) IsTrueConst() bool {
	return p.Domain() == trueDomain
}

// IsFalseConst reports whether p is FalsePredicate.
func (p Predicate) IsFalseConst() bool {
	return p.Domain() == falseDomain
}

// IsConst reports whether p is either TruePredicate or FalsePredicate.
func (p Predicate) IsConst() bool {
	d := p.Domain()
	return d == trueDomain || d == falseDomain
}

// Not returns the logical negation of p. For all valid predicates, Not is an
// involution (p.Not().Not() == p): [x >= v] negates to [x <= v-1], [x == v]
// negates to [x != v], and TruePredicate negates to FalsePredicate.
func (p Predicate) Not() Predicate {
	dom := DomainID(p >> domainShift)
	if dom.isSentinel() {
		if dom == NoDomain {
			return NoPredicate
		}
		// trueDomain (0x3FFFFFFE) ^ 3 == falseDomain (0x3FFFFFFD), and vice versa.
		return Predicate(uint64(dom^3) << domainShift)
	}
	kind := PredicateKind((p >> kindShift) & kindMask)
	val := int32(uint32(p))
	if kind <= PredLE {
		// PredGE (0) -> val - 1; PredLE (1) -> val + 1.
		val += int32(kind)*2 - 1
	}
	// PredGE(0)^1 == PredLE(1) and PredEQ(2)^1 == PredNE(3).
	return Predicate(uint64(uint32(val)) | (uint64(kind^1) << kindShift) | (uint64(dom) << domainShift))
}

// String formats p in human-readable form (e.g., "[x0 >= 5]" or "true").
func (p Predicate) String() string {
	switch p.Domain() {
	case trueDomain:
		return "true"
	case falseDomain:
		return "false"
	case NoDomain:
		return "<none>"
	default:
		return fmt.Sprintf("[x%d %s %d]", p.Domain(), p.Kind(), p.Value())
	}
}

func (d DomainID) isSentinel() bool {
	return d >= falseDomain
}
