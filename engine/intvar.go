package engine

import "math"

// IntVar is a zero-allocation affine view over an underlying DomainID,
// representing the linear expression Scale*x[ID] + Offset.
// When ID == NoDomain (or Scale == 0), IntVar represents the constant Offset.
type IntVar struct {
	ID     DomainID
	Scale  int32
	Offset int32
}

// NewIntVar returns the identity view over the domain id.
func NewIntVar(id DomainID) IntVar {
	return IntVar{ID: id, Scale: 1, Offset: 0}
}

// ConstVar returns an IntVar representing the constant integer v.
func ConstVar(v int32) IntVar {
	return IntVar{ID: NoDomain, Scale: 0, Offset: v}
}

// IsConst reports whether v represents a constant integer rather than a variable view.
func (v IntVar) IsConst() bool {
	return v.ID == NoDomain || v.Scale == 0
}

// OffsetBy returns the affine view v + d.
func (v IntVar) OffsetBy(d int32) IntVar {
	if v.IsConst() {
		return ConstVar(v.Offset + d)
	}
	return IntVar{ID: v.ID, Scale: v.Scale, Offset: v.Offset + d}
}

// ScaleBy returns the affine view k * v. Scaling by zero yields ConstVar(0).
func (v IntVar) ScaleBy(k int32) IntVar {
	if k == 0 {
		return ConstVar(0)
	}
	if v.IsConst() {
		return ConstVar(v.Offset * k)
	}
	return IntVar{ID: v.ID, Scale: v.Scale * k, Offset: v.Offset * k}
}

// Negate returns the affine view -v.
func (v IntVar) Negate() IntVar {
	return v.ScaleBy(-1)
}

// GE returns the atomic predicate representing [v >= val].
// Negative scales flip the underlying bound direction to PredLE.
func (v IntVar) GE(val int32) Predicate {
	if v.IsConst() {
		return constBoolPredicate(v.Offset >= val)
	}
	diff := int64(val) - int64(v.Offset)
	switch v.Scale {
	case 1:
		return clampedGE(v.ID, diff)
	case -1:
		return clampedLE(v.ID, -diff)
	}
	if v.Scale > 0 {
		return clampedGE(v.ID, ceilDivInt64(diff, int64(v.Scale)))
	}
	return clampedLE(v.ID, floorDivInt64(-diff, -int64(v.Scale)))
}

// LE returns the atomic predicate representing [v <= val].
// Negative scales flip the underlying bound direction to PredGE.
func (v IntVar) LE(val int32) Predicate {
	if v.IsConst() {
		return constBoolPredicate(v.Offset <= val)
	}
	diff := int64(val) - int64(v.Offset)
	switch v.Scale {
	case 1:
		return clampedLE(v.ID, diff)
	case -1:
		return clampedGE(v.ID, -diff)
	}
	if v.Scale > 0 {
		return clampedLE(v.ID, floorDivInt64(diff, int64(v.Scale)))
	}
	return clampedGE(v.ID, ceilDivInt64(-diff, -int64(v.Scale)))
}

// EQ returns the atomic predicate representing [v == val].
// Returns FalsePredicate if val - Offset is not divisible by Scale.
func (v IntVar) EQ(val int32) Predicate {
	if v.IsConst() {
		return constBoolPredicate(v.Offset == val)
	}
	diff := int64(val) - int64(v.Offset)
	var q int64
	switch v.Scale {
	case 1:
		q = diff
	case -1:
		q = -diff
	default:
		scale := int64(v.Scale)
		if diff%scale != 0 {
			return FalsePredicate
		}
		q = diff / scale
	}
	// Leave ±1 headroom inside int32 so Predicate.Not() never overflows.
	if q < math.MinInt32+1 || q > math.MaxInt32-1 {
		return FalsePredicate
	}
	return PredEqual(v.ID, int32(q))
}

// NE returns the atomic predicate representing [v != val].
func (v IntVar) NE(val int32) Predicate {
	return v.EQ(val).Not()
}

// BoolVar is a [0, 1] integer domain treated as a Boolean variable (1 = true, 0 = false).
type BoolVar struct {
	ID DomainID
}

// NewBoolVar wraps a [0, 1] DomainID as a BoolVar.
func NewBoolVar(id DomainID) BoolVar {
	return BoolVar{ID: id}
}

// True returns the predicate [b >= 1].
func (b BoolVar) True() Predicate {
	return PredLowerBound(b.ID, 1)
}

// False returns the predicate [b <= 0].
func (b BoolVar) False() Predicate {
	return PredUpperBound(b.ID, 0)
}

// IntVar returns the [0, 1] IntVar view of b.
func (b BoolVar) IntVar() IntVar {
	return NewIntVar(b.ID)
}

// floorDiv64 is the int32 wrapper over floorDivInt64 for integer division with b > 0.
func floorDiv64(a, b int64) int32 {
	return int32(floorDivInt64(a, b))
}

// ceilDiv64 is the int32 wrapper over ceilDivInt64 for integer division with b > 0.
func ceilDiv64(a, b int64) int32 {
	return int32(ceilDivInt64(a, b))
}

// floorDivInt64 returns floor(a / b) for b > 0, rounding negative quotients
// toward -infinity rather than truncating toward zero.
func floorDivInt64(a, b int64) int64 {
	q := a / b
	if a%b < 0 {
		q--
	}
	return q
}

// ceilDivInt64 returns ceil(a / b) for b > 0, rounding positive remainders
// toward +infinity rather than truncating toward zero.
func ceilDivInt64(a, b int64) int64 {
	q := a / b
	if a%b > 0 {
		q++
	}
	return q
}

func constBoolPredicate(cond bool) Predicate {
	if cond {
		return TruePredicate
	}
	return FalsePredicate
}

// clampedGE/clampedLE clamp bounds relative to the valid domain range
// [MinInt32+1, MaxInt32-1] so GE(t).Not() == LE(t-1) holds everywhere and
// neither p nor p.Not() can ever produce a math.MinInt32/math.MaxInt32 sentinel.
func clampedGE(id DomainID, bound int64) Predicate {
	if bound > math.MaxInt32-1 {
		return FalsePredicate
	}
	if bound <= math.MinInt32+1 {
		return TruePredicate
	}
	return PredLowerBound(id, int32(bound))
}

func clampedLE(id DomainID, bound int64) Predicate {
	if bound < math.MinInt32+1 {
		return FalsePredicate
	}
	if bound >= math.MaxInt32-1 {
		return TruePredicate
	}
	return PredUpperBound(id, int32(bound))
}
