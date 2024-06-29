package constraints

import (
	"github.com/rhartert/yacs/yacs/core"
)

type DiffVar struct {
	x, y core.VarIntSet

	baseConstraint
}

func NewDiffVar(x, y core.VarIntSet) core.Constraint {
	return &DiffVar{x: x, y: y}
}

func (c *DiffVar) Init() bool {
	c.idempotent = true
	c.x.WatchAssign(c)
	c.y.WatchAssign(c)
	return c.Propagate()
}

func (c *DiffVar) Propagate() bool {
	if c.x.IsAssigned() {
		return c.y.Assign(c.x.Min())
	}
	if c.y.IsAssigned() {
		return c.x.Assign(c.y.Min())
	}
	return true
}

type DiffVal struct {
	x core.VarIntRange
	v int

	baseConstraint
}

func (c *DiffVal) Init() bool {
	c.idempotent = true
	c.x.WatchBounds(c)
	return c.Propagate()
}

func (c *DiffVal) Propagate() bool {
	if c.x.Min() == c.v {
		return c.x.UpdateMin(c.v + 1)
	}
	if c.x.Max() == c.v {
		return c.x.UpdateMax(c.v - 1)
	}
	return true
}
