package propagators

import "github.com/rhartert/yacs/engine"

// ReifiedEQ enforces the full reification b <=> (x == y + offset), propagating
// bounds and assignments when b is true, disequality when b is false, and
// inferring b from disjoint intervals, interior holes, or matching assignments.
//
// Soundness invariant for disjoint-interval explanations: whenever ub(x) < lb(y) + offset,
// any split in [ub(x), lb(y) + offset - 1] makes both [x <= split] and
// [y >= split - offset + 1] currently true while strictly separating x from y + offset.
type ReifiedEQ struct {
	b        engine.BoolVar
	x        engine.IntVar
	y        engine.IntVar
	offset   int32
	sameView bool

	reason [3]engine.Predicate
}

// NewReifiedEQ creates a propagator enforcing b <=> (x == y + offset).
func NewReifiedEQ(b engine.BoolVar, x, y engine.IntVar, offset int32) *ReifiedEQ {
	return &ReifiedEQ{
		b:        b,
		x:        x,
		y:        y,
		offset:   offset,
		sameView: sameAffineBasis(x, y),
	}
}

// AddReifiedEQ adds a ReifiedEQ propagator enforcing b <=> (x == y + offset).
func AddReifiedEQ(s *engine.Solver, b engine.BoolVar, x, y engine.IntVar, offset int32) error {
	return s.AddPropagator(NewReifiedEQ(b, x, y, offset))
}

// Priority returns engine.PriorityFast.
func (p *ReifiedEQ) Priority() int {
	return engine.PriorityFast
}

// Init registers watches on b, x, and y. Watching EventAny on x and y ensures
// interior hole removals wake the propagator when the opposite variable is fixed.
func (p *ReifiedEQ) Init(ctx *engine.InitContext) error {
	if p.sameView {
		return nil
	}
	ctx.WatchAssign(p.b.IntVar())
	if !p.x.IsConst() {
		ctx.WatchDomain(p.x.ID, engine.EventAny)
	}
	if !p.y.IsConst() {
		ctx.WatchDomain(p.y.ID, engine.EventAny)
	}
	return nil
}

// Propagate enforces b <=> (x == y + offset) based on the current truth value of b.
func (p *ReifiedEQ) Propagate(ctx *engine.PropagationContext) bool {
	if p.sameView {
		if int64(p.x.Offset)-int64(p.y.Offset) == int64(p.offset) {
			return ctx.Post(p.b.True(), nil)
		}
		return ctx.Post(p.b.False(), nil)
	}

	switch ctx.Eval(p.b.True()) {
	case engine.TruthTrue:
		return p.propagateEqual(ctx)
	case engine.TruthFalse:
		return p.propagateNotEqual(ctx)
	default:
		return p.propagateUnknown(ctx)
	}
}

// AddReifiedLE enforces b <=> (x <= y + offset) using two half-reified LinearLE
// propagators: b -> (x - y <= offset) and !b -> (y - x <= -offset - 1).
func AddReifiedLE(s *engine.Solver, b engine.BoolVar, x, y engine.IntVar, offset int32) error {
	if err := AddHalfReifiedLE(s, b.True(), x, y, offset); err != nil {
		return err
	}
	return s.AddPropagator(newLinearLE64(b.False(), []engine.IntVar{y, x.Negate()}, -int64(offset)-1))
}

// AddHalfReifiedLE enforces guard -> (x <= y + offset) as a half-reified LinearLE.
func AddHalfReifiedLE(s *engine.Solver, guard engine.Predicate, x, y engine.IntVar, offset int32) error {
	return s.AddPropagator(NewHalfReifiedLinearLE(guard, []engine.IntVar{x, y.Negate()}, offset))
}

// AddClause adds the permanent clause (lits[0] ∨ ... ∨ lits[k-1]) to s.
func AddClause(s *engine.Solver, lits ...engine.Predicate) bool {
	return s.AddClause(lits...)
}

// AddBoolAnd enforces b <=> (lits[0] ∧ ... ∧ lits[k-1]) via static nogoods:
// b ∧ !lits[i] → ⊥ for each i, and !b ∧ lits[0] ∧ ... ∧ lits[k-1] → ⊥.
func AddBoolAnd(s *engine.Solver, b engine.BoolVar, lits ...engine.Predicate) bool {
	for _, lit := range lits {
		if !s.AddNogood(b.True(), lit.Not()) {
			return false
		}
	}
	nogood := make([]engine.Predicate, 0, len(lits)+1)
	nogood = append(nogood, b.False())
	nogood = append(nogood, lits...)
	return s.AddNogood(nogood...)
}

// AddBoolOr enforces b <=> (lits[0] ∨ ... ∨ lits[k-1]) via static nogoods:
// !b ∧ lits[i] → ⊥ for each i, and b ∧ !lits[0] ∧ ... ∧ !lits[k-1] → ⊥.
func AddBoolOr(s *engine.Solver, b engine.BoolVar, lits ...engine.Predicate) bool {
	for _, lit := range lits {
		if !s.AddNogood(b.False(), lit) {
			return false
		}
	}
	nogood := make([]engine.Predicate, 0, len(lits)+1)
	nogood = append(nogood, b.True())
	for _, lit := range lits {
		nogood = append(nogood, lit.Not())
	}
	return s.AddNogood(nogood...)
}

// propagateEqual enforces x == y + offset given b == true.
func (p *ReifiedEQ) propagateEqual(ctx *engine.PropagationContext) bool {
	xLB, xUB := int64(ctx.LowerBound(p.x)), int64(ctx.UpperBound(p.x))
	yLB, yUB := int64(ctx.LowerBound(p.y)), int64(ctx.UpperBound(p.y))
	off := int64(p.offset)

	if r1, r2, disjoint := p.disjointBoundsReason(xLB, xUB, yLB, yUB, off); disjoint {
		p.reason[0] = p.b.True()
		p.reason[1] = r1
		p.reason[2] = r2
		return ctx.Conflict(p.reason[:3])
	}

	if xLB == xUB {
		p.reason[0] = p.b.True()
		p.reason[1] = varEQ64(p.x, xLB)
		return ctx.Post(varEQ64(p.y, xLB-off), p.reason[:2])
	}
	if yLB == yUB {
		p.reason[0] = p.b.True()
		p.reason[1] = varEQ64(p.y, yLB)
		return ctx.Post(varEQ64(p.x, yLB+off), p.reason[:2])
	}

	if yLB+off > xLB {
		p.reason[0] = p.b.True()
		p.reason[1] = varGE64(p.y, yLB)
		if !ctx.Post(varGE64(p.x, yLB+off), p.reason[:2]) {
			return false
		}
	}
	if yUB+off < xUB {
		p.reason[0] = p.b.True()
		p.reason[1] = varLE64(p.y, yUB)
		if !ctx.Post(varLE64(p.x, yUB+off), p.reason[:2]) {
			return false
		}
	}

	xLB, xUB = int64(ctx.LowerBound(p.x)), int64(ctx.UpperBound(p.x))
	yLB, yUB = int64(ctx.LowerBound(p.y)), int64(ctx.UpperBound(p.y))
	if xLB == xUB {
		p.reason[0] = p.b.True()
		p.reason[1] = varEQ64(p.x, xLB)
		return ctx.Post(varEQ64(p.y, xLB-off), p.reason[:2])
	}
	if xLB-off > yLB {
		p.reason[0] = p.b.True()
		p.reason[1] = varGE64(p.x, xLB)
		if !ctx.Post(varGE64(p.y, xLB-off), p.reason[:2]) {
			return false
		}
	}
	if xUB-off < yUB {
		p.reason[0] = p.b.True()
		p.reason[1] = varLE64(p.x, xUB)
		if !ctx.Post(varLE64(p.y, xUB-off), p.reason[:2]) {
			return false
		}
	}

	yLB, yUB = int64(ctx.LowerBound(p.y)), int64(ctx.UpperBound(p.y))
	if yLB == yUB && !ctx.IsAssigned(p.x) {
		p.reason[0] = p.b.True()
		p.reason[1] = varEQ64(p.y, yLB)
		return ctx.Post(varEQ64(p.x, yLB+off), p.reason[:2])
	}
	return true
}

// propagateNotEqual enforces x != y + offset given b == false.
func (p *ReifiedEQ) propagateNotEqual(ctx *engine.PropagationContext) bool {
	off := int64(p.offset)
	if ctx.IsAssigned(p.x) {
		v := int64(ctx.Value(p.x))
		target := v - off
		if varContains64(ctx, p.y, target) {
			p.reason[0] = p.b.False()
			p.reason[1] = varEQ64(p.x, v)
			return ctx.Post(varNE64(p.y, target), p.reason[:2])
		}
		return true
	}
	if ctx.IsAssigned(p.y) {
		w := int64(ctx.Value(p.y))
		target := w + off
		if varContains64(ctx, p.x, target) {
			p.reason[0] = p.b.False()
			p.reason[1] = varEQ64(p.y, w)
			return ctx.Post(varNE64(p.x, target), p.reason[:2])
		}
	}
	return true
}

// propagateUnknown infers b when domains prove x == y + offset or x != y + offset.
func (p *ReifiedEQ) propagateUnknown(ctx *engine.PropagationContext) bool {
	xLB, xUB := int64(ctx.LowerBound(p.x)), int64(ctx.UpperBound(p.x))
	yLB, yUB := int64(ctx.LowerBound(p.y)), int64(ctx.UpperBound(p.y))
	off := int64(p.offset)

	if r1, r2, disjoint := p.disjointBoundsReason(xLB, xUB, yLB, yUB, off); disjoint {
		p.reason[0] = r1
		p.reason[1] = r2
		return ctx.Post(p.b.False(), p.reason[:2])
	}

	if xLB == xUB {
		if yLB == yUB {
			// Disjoint checks above guarantee xLB == yLB + off here.
			p.reason[0] = varEQ64(p.x, xLB)
			p.reason[1] = varEQ64(p.y, yLB)
			return ctx.Post(p.b.True(), p.reason[:2])
		}
		if !varContains64(ctx, p.y, xLB-off) {
			p.reason[0] = varEQ64(p.x, xLB)
			p.reason[1] = varNE64(p.y, xLB-off)
			return ctx.Post(p.b.False(), p.reason[:2])
		}
		return true
	}

	if yLB == yUB && !varContains64(ctx, p.x, yLB+off) {
		p.reason[0] = varEQ64(p.y, yLB)
		p.reason[1] = varNE64(p.x, yLB+off)
		return ctx.Post(p.b.False(), p.reason[:2])
	}
	return true
}

// disjointBoundsReason returns a midpoint-lifted separating pair of bounds
// whenever [xLB, xUB] and [yLB+off, yUB+off] are strictly disjoint.
func (p *ReifiedEQ) disjointBoundsReason(
	xLB, xUB, yLB, yUB, off int64,
) (r1, r2 engine.Predicate, disjoint bool) {
	if xUB < yLB+off {
		split := midpointInt64(xUB, yLB+off-1)
		return varLE64(p.x, split), varGE64(p.y, split-off+1), true
	}
	if xLB > yUB+off {
		split := midpointInt64(yUB+off+1, xLB)
		return varGE64(p.x, split), varLE64(p.y, split-off-1), true
	}
	return engine.NoPredicate, engine.NoPredicate, false
}

// sameAffineBasis reports whether x and y have a constant difference
// (x - y == x.Offset - y.Offset) because both are constants or share ID and Scale.
func sameAffineBasis(x, y engine.IntVar) bool {
	if x.IsConst() && y.IsConst() {
		return true
	}
	return !x.IsConst() && !y.IsConst() && x.ID == y.ID && x.Scale == y.Scale
}

func midpointInt64(lo, hi int64) int64 {
	return lo + (hi-lo)/2
}
