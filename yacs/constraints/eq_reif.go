package constraints

import "github.com/rhartert/yacs/yacs/core"

// EqualReifInt: b <=> x == v
type EqualReif struct {
	b core.VarBool
	x core.VarIntSet
	v int

	baseConstraint
}

func (c *EqualReif) Init() bool {
	c.b.WatchAssign(c)
	c.x.WatchBounds(c)
	c.idempotent = true
	return c.Propagate()
}

func (c *EqualReif) Propagate() bool {
	switch {
	case c.b.IsTrue():
		return c.x.Assign(c.v)
	case c.b.IsFalse():
		return c.x.Remove(c.v)
	case !c.x.Contains(c.v):
		return c.b.AssignFalse()
	case c.x.IsAssigned() && c.x.Min() == c.v:
		return c.b.AssignTrue()
	default:
		return true
	}
}
