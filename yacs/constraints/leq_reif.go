package constraints

import "github.com/rhartert/yacs/yacs/core"

// LowerEqual: b <=> lhs <= rhs
type LowerEqualReif struct {
	lhs core.VarIntRange
	rhs core.VarIntRange
	b   core.VarBool

	baseConstraint
}

func NewLowerEqualReif(lhs, rhs core.VarIntRange, b core.VarBool) *LowerEqualReif {
	return &LowerEqualReif{
		lhs: lhs,
		rhs: rhs,
		b:   b,
	}
}

func (c *LowerEqualReif) Init() bool {
	c.idempotent = true
	c.lhs.WatchBounds(c)
	c.rhs.WatchBounds(c)
	c.b.WatchAssign(c)
	return c.Propagate()
}

// LowerEqual: b <=> lhs <= rhs
func (c *LowerEqualReif) Propagate() bool {
	switch {
	case c.b.IsTrue(): // lhs <= rhs
		return c.lhs.UpdateMax(c.rhs.Max()) && c.rhs.UpdateMin(c.lhs.Min())
	case c.b.IsFalse(): // rhs < lhs
		return c.rhs.UpdateMax(c.lhs.Max()-1) && c.lhs.UpdateMin(c.lhs.Min()+1)
	case c.lhs.Max() <= c.rhs.Min(): // lhs <= rhs
		return c.b.AssignTrue()
	case c.rhs.Max() < c.lhs.Min(): // rhs < lhs
		return c.b.AssignFalse()
	default:
		return true
	}

}
