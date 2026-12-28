// Package cumulative implements explained cumulative scheduling propagators
// for YACS.
package cumulative

import (
	"math"

	"github.com/rhartert/yacs/engine"
)

// Task describes a single non-preemptive resource-consuming activity for
// cumulative scheduling: it occupies Demand units of resource over
// [Start, Start + Duration). Demands are assumed non-negative; Duration must be >= 0.
type Task struct {
	Start    engine.IntVar
	Duration int32
	Demand   engine.IntVar
}

const excludeNone = -1

// Package-internal 64-bit affine predicate helpers so propagators can compute
// shifted bounds (e.g., t - dur + 1) in int64 without int32 overflow before
// translating to atomic engine.Predicate values.

func varGE64(v engine.IntVar, val int64) engine.Predicate {
	if v.IsConst() {
		if int64(v.Offset) >= val {
			return engine.TruePredicate
		}
		return engine.FalsePredicate
	}
	diff := val - int64(v.Offset)
	if v.Scale == 1 {
		return clampedGE(v.ID, diff)
	}
	if v.Scale == -1 {
		return clampedLE(v.ID, -diff)
	}
	if v.Scale > 0 {
		return clampedGE(v.ID, ceilDivInt64(diff, int64(v.Scale)))
	}
	return clampedLE(v.ID, floorDivInt64(-diff, -int64(v.Scale)))
}

func varLE64(v engine.IntVar, val int64) engine.Predicate {
	if v.IsConst() {
		if int64(v.Offset) <= val {
			return engine.TruePredicate
		}
		return engine.FalsePredicate
	}
	diff := val - int64(v.Offset)
	if v.Scale == 1 {
		return clampedLE(v.ID, diff)
	}
	if v.Scale == -1 {
		return clampedGE(v.ID, -diff)
	}
	if v.Scale > 0 {
		return clampedLE(v.ID, floorDivInt64(diff, int64(v.Scale)))
	}
	return clampedGE(v.ID, ceilDivInt64(-diff, -int64(v.Scale)))
}

// clampedGE/clampedLE clamp bounds relative to [MinInt32+1, MaxInt32-1] so
// Predicate.Not() never overflows int32 and tracker sentinels are never hit.
func clampedGE(id engine.DomainID, bound int64) engine.Predicate {
	if bound > math.MaxInt32-1 {
		return engine.FalsePredicate
	}
	if bound <= math.MinInt32+1 {
		return engine.TruePredicate
	}
	return engine.PredLowerBound(id, int32(bound))
}

func clampedLE(id engine.DomainID, bound int64) engine.Predicate {
	if bound < math.MinInt32+1 {
		return engine.FalsePredicate
	}
	if bound >= math.MaxInt32-1 {
		return engine.TruePredicate
	}
	return engine.PredUpperBound(id, int32(bound))
}

// floorDivInt64 returns floor(a / b) for b > 0, rounding toward -infinity.
func floorDivInt64(a, b int64) int64 {
	q := a / b
	if a%b < 0 {
		q--
	}
	return q
}

// ceilDivInt64 returns ceil(a / b) for b > 0, rounding toward +infinity.
func ceilDivInt64(a, b int64) int64 {
	q := a / b
	if a%b > 0 {
		q++
	}
	return q
}
