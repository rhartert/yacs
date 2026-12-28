// Package propagators implements explained CP propagators for YACS.
package propagators

import (
	"math"

	"github.com/rhartert/yacs/engine"
)

// LinearLE propagates the linear inequality Σ terms[i] <= rhs, optionally
// half-reified by a guard predicate (guard -> Σ terms[i] <= rhs).
//
// All constant terms, affine offsets, and duplicate domain references are folded
// at construction time into distinct (DomainID, int64 scale) pairs and an int64
// rhs so intermediate sums never overflow int32. Explanations use exact slack
// lifting: for any propagated bound [x_i <= newUB] (scale_i > 0), the slack
// s_i*(newUB+1) - rhsForI - 1 is distributed across other terms j != i without
// ever dropping Σ_{j!=i} liftedMin_j + s_i*(newUB+1) to or below rhs.
type LinearLE struct {
	terms    []linearTerm
	rhs      int64
	guard    engine.Predicate
	hasGuard bool
	vacuous  bool

	// Reusable per-Propagate scratch buffers (zero steady-state allocations).
	minTerms  []int64
	curBounds []int64
	reasonBuf []engine.Predicate
}

type linearTerm struct {
	id      engine.DomainID
	scale   int64
	initMin int64 // initLB(id) if scale > 0, else initUB(id)
}

// NewLinearLE creates an unconditional propagator enforcing Σ terms[i] <= rhs.
func NewLinearLE(terms []engine.IntVar, rhs int32) *LinearLE {
	return newLinearLE64(engine.NoPredicate, terms, int64(rhs))
}

// NewHalfReifiedLinearLE creates a propagator enforcing guard -> (Σ terms[i] <= rhs).
// Passing engine.NoPredicate or engine.TruePredicate produces an unconditional
// propagator; passing engine.FalsePredicate produces a vacuously satisfied one.
func NewHalfReifiedLinearLE(guard engine.Predicate, terms []engine.IntVar, rhs int32) *LinearLE {
	return newLinearLE64(guard, terms, int64(rhs))
}

// AddLinearEQ posts Σ terms[i] == rhs as a pair of complementary LinearLE
// propagators: Σ terms[i] <= rhs and Σ (-terms[i]) <= -rhs.
func AddLinearEQ(s *engine.Solver, terms []engine.IntVar, rhs int32) error {
	if err := s.AddPropagator(NewLinearLE(terms, rhs)); err != nil {
		return err
	}
	neg := make([]engine.IntVar, len(terms))
	for i, t := range terms {
		neg[i] = t.Negate()
	}
	return s.AddPropagator(newLinearLE64(engine.NoPredicate, neg, -int64(rhs)))
}

// Priority returns engine.PriorityFast.
func (p *LinearLE) Priority() int {
	return engine.PriorityFast
}

// Init caches immutable initial domain bounds, allocates scratch buffers, and
// registers lower-bound (or flipped upper-bound for negative scales) watches.
func (p *LinearLE) Init(ctx *engine.InitContext) error {
	if p.vacuous {
		return nil
	}

	if p.hasGuard {
		ctx.WatchDomain(p.guard.Domain(), guardWatchEvents(p.guard))
	}

	for i := range p.terms {
		t := &p.terms[i]
		base := engine.NewIntVar(t.id)
		if t.scale > 0 {
			t.initMin = int64(ctx.InitLowerBound(base))
			ctx.WatchDomain(t.id, engine.EventLowerBound)
		} else {
			t.initMin = int64(ctx.InitUpperBound(base))
			ctx.WatchDomain(t.id, engine.EventUpperBound)
		}
	}

	n := len(p.terms)
	p.minTerms = make([]int64, n)
	p.curBounds = make([]int64, n)
	p.reasonBuf = make([]engine.Predicate, 0, n+1)
	return nil
}

// Propagate enforces (guard ->) Σ terms[i] <= rhs using int64 sums and
// slack-lifted explanations.
func (p *LinearLE) Propagate(ctx *engine.PropagationContext) bool {
	if p.vacuous {
		return true
	}

	guardActive := true
	if p.hasGuard {
		switch ctx.Eval(p.guard) {
		case engine.TruthFalse:
			return true
		case engine.TruthUnknown:
			guardActive = false
		}
	}

	minSum := p.computeMinSum(ctx)
	if minSum > p.rhs {
		slack := minSum - p.rhs - 1
		if !guardActive {
			reason := p.buildSumReason(excludeNone, slack, false)
			return ctx.Post(p.guard.Not(), reason)
		}
		reason := p.buildSumReason(excludeNone, slack, p.hasGuard)
		return ctx.Conflict(reason)
	}
	if !guardActive {
		return true
	}

	for i := range p.terms {
		rhsForI := p.rhs - (minSum - p.minTerms[i])
		if !p.tightenTerm(ctx, i, rhsForI) {
			return false
		}
	}
	return true
}

// newLinearLE64 folds constants, offsets, and duplicate domain references into
// canonical distinct linearTerms with an int64 right-hand side.
func newLinearLE64(guard engine.Predicate, terms []engine.IntVar, rhs int64) *LinearLE {
	if guard.IsFalseConst() {
		return &LinearLE{vacuous: true}
	}
	hasGuard := guard != engine.NoPredicate && !guard.IsTrueConst()
	if !hasGuard {
		guard = engine.NoPredicate
	}

	merged, foldedRHS := foldLinearTerms(terms, rhs)
	vacuous := len(merged) == 0 && foldedRHS >= 0
	return &LinearLE{
		terms:    merged,
		rhs:      foldedRHS,
		guard:    guard,
		hasGuard: hasGuard,
		vacuous:  vacuous,
	}
}

// foldLinearTerms folds constant terms and affine offsets into rhs and merges
// terms sharing a DomainID (dropping pairs whose scales cancel to zero).
func foldLinearTerms(terms []engine.IntVar, rhs int64) ([]linearTerm, int64) {
	if len(terms) == 0 {
		return nil, rhs
	}

	merged := make([]linearTerm, 0, len(terms))
	var idxByDom map[engine.DomainID]int
	if len(terms) > 8 {
		idxByDom = make(map[engine.DomainID]int, len(terms))
	}

	for _, v := range terms {
		rhs -= int64(v.Offset)
		if v.IsConst() {
			continue
		}
		if idxByDom != nil {
			if idx, ok := idxByDom[v.ID]; ok {
				merged[idx].scale += int64(v.Scale)
				continue
			}
			idxByDom[v.ID] = len(merged)
			merged = append(merged, linearTerm{id: v.ID, scale: int64(v.Scale)})
			continue
		}

		found := false
		for i := range merged {
			if merged[i].id == v.ID {
				merged[i].scale += int64(v.Scale)
				found = true
				break
			}
		}
		if !found {
			merged = append(merged, linearTerm{id: v.ID, scale: int64(v.Scale)})
		}
	}

	out := merged[:0]
	for _, t := range merged {
		if t.scale != 0 {
			out = append(out, t)
		}
	}
	return out, rhs
}

// computeMinSum evaluates each term's current minimum contribution and caches
// both the minimum term value and the underlying variable bound for reasons.
func (p *LinearLE) computeMinSum(ctx *engine.PropagationContext) int64 {
	var sum int64
	for i, t := range p.terms {
		base := engine.NewIntVar(t.id)
		var bound int64
		if t.scale > 0 {
			bound = int64(ctx.LowerBound(base))
		} else {
			bound = int64(ctx.UpperBound(base))
		}
		mt := t.scale * bound
		p.curBounds[i] = bound
		p.minTerms[i] = mt
		sum += mt
	}
	return sum
}

// tightenTerm narrows term idx's upper side (ub if scale > 0, lb if scale < 0)
// whenever rhsForIdx strictly improves its current domain bound.
func (p *LinearLE) tightenTerm(ctx *engine.PropagationContext, idx int, rhsForIdx int64) bool {
	t := p.terms[idx]
	base := engine.NewIntVar(t.id)
	if t.scale > 0 {
		if t.scale*int64(ctx.UpperBound(base)) <= rhsForIdx {
			return true
		}
		var newUB, slack int64
		if t.scale == 1 {
			newUB = rhsForIdx
		} else {
			newUB = floorDivInt64(rhsForIdx, t.scale)
			// Negation of [x <= newUB] is [x >= newUB+1], giving exact slack
			// s*(newUB+1) - rhsForIdx - 1 >= 0.
			slack = t.scale*(newUB+1) - rhsForIdx - 1
		}
		reason := p.buildSumReason(idx, slack, p.hasGuard)
		return ctx.Post(clampedLE(t.id, newUB), reason)
	}

	if t.scale*int64(ctx.LowerBound(base)) <= rhsForIdx {
		return true
	}
	var newLB, slack int64
	if t.scale == -1 {
		newLB = -rhsForIdx
	} else {
		absScale := -t.scale
		newLB = ceilDivInt64(-rhsForIdx, absScale)
		// Negation of [x >= newLB] is [x <= newLB-1], contributing -absScale*(newLB-1).
		slack = -absScale*(newLB-1) - rhsForIdx - 1
	}
	reason := p.buildSumReason(idx, slack, p.hasGuard)
	return ctx.Post(clampedGE(t.id, newLB), reason)
}

const excludeNone = -1

// buildSumReason constructs a slack-lifted conjunction of currently true bounds
// over all terms except exclude (pass excludeNone / < 0 to include all terms)
// such that the total relaxation never exceeds slack. Bounds relaxed back to a
// domain's immutable initial bound are omitted.
func (p *LinearLE) buildSumReason(exclude int, slack int64, includeGuard bool) []engine.Predicate {
	buf := p.reasonBuf[:0]
	if includeGuard {
		buf = append(buf, p.guard)
	}

	for j, t := range p.terms {
		if j == exclude {
			continue
		}
		cur := p.curBounds[j]
		if t.scale > 0 {
			steps := cur - t.initMin
			if steps <= 0 {
				continue
			}
			if slack > 0 {
				var relax int64
				if t.scale == 1 {
					relax = min(slack, steps)
					slack -= relax
				} else {
					relax = min(slack/t.scale, steps)
					slack -= relax * t.scale
				}
				cur -= relax
				if cur <= t.initMin {
					continue
				}
			}
			buf = append(buf, engine.PredLowerBound(t.id, int32(cur)))
		} else {
			absScale := -t.scale
			steps := t.initMin - cur
			if steps <= 0 {
				continue
			}
			if slack > 0 {
				var relax int64
				if absScale == 1 {
					relax = min(slack, steps)
					slack -= relax
				} else {
					relax = min(slack/absScale, steps)
					slack -= relax * absScale
				}
				cur += relax
				if cur >= t.initMin {
					continue
				}
			}
			buf = append(buf, engine.PredUpperBound(t.id, int32(cur)))
		}
	}

	p.reasonBuf = buf
	return buf
}

// guardWatchEvents returns the domain events that can transition guard from
// Unknown to True so half-reified propagators activate immediately.
func guardWatchEvents(guard engine.Predicate) engine.DomainEvent {
	switch guard.Kind() {
	case engine.PredGE:
		return engine.EventLowerBound
	case engine.PredLE:
		return engine.EventUpperBound
	case engine.PredEQ:
		return engine.EventAssign
	default: // engine.PredNE
		return engine.EventBounds | engine.EventRemoval
	}
}

// Shared package-internal 64-bit affine predicate helpers so propagators can
// compute shifted bounds (e.g., y + offset, t - dur + 1) in int64 without int32
// overflow before translating to atomic engine.Predicate values.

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

func varEQ64(v engine.IntVar, val int64) engine.Predicate {
	if v.IsConst() {
		if int64(v.Offset) == val {
			return engine.TruePredicate
		}
		return engine.FalsePredicate
	}
	diff := val - int64(v.Offset)
	var q int64
	switch v.Scale {
	case 1:
		q = diff
	case -1:
		q = -diff
	default:
		scale := int64(v.Scale)
		if diff%scale != 0 {
			return engine.FalsePredicate
		}
		q = diff / scale
	}
	if q < math.MinInt32+1 || q > math.MaxInt32-1 {
		return engine.FalsePredicate
	}
	return engine.PredEqual(v.ID, int32(q))
}

func varNE64(v engine.IntVar, val int64) engine.Predicate {
	return varEQ64(v, val).Not()
}

func varContains64(ctx *engine.PropagationContext, v engine.IntVar, val int64) bool {
	if val < int64(ctx.LowerBound(v)) || val > int64(ctx.UpperBound(v)) {
		return false
	}
	return ctx.Contains(v, int32(val))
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
