package constraints

import "github.com/rhartert/yacs/yacs/core"

// LowerEqual: lhs <= rhs + offset
type LowerEqual struct {
	lhs    core.VarIntRange
	rhs    core.VarIntRange
	offset int

	baseConstraint
}

func NewLowerEqual(lhs, rhs core.VarIntRange, offset int) *LowerEqual {
	return &LowerEqual{
		lhs:    lhs,
		rhs:    rhs,
		offset: offset,
	}
}

func (c *LowerEqual) Init() bool {
	c.idempotent = true
	c.lhs.WatchBounds(c)
	c.rhs.WatchBounds(c)
	return c.Propagate()
}

func (leq *LowerEqual) Propagate() bool {
	return leq.lhs.UpdateMax(leq.rhs.Max()+leq.offset) &&
		leq.rhs.UpdateMin(leq.lhs.Min()-leq.offset)
}
