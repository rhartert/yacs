package constraints

import "github.com/rhartert/yacs/yacs/core"

// LowerEqual: lhs <= rhs
type LowerEqual struct {
	lhs core.VarIntRange
	rhs core.VarIntRange

	baseConstraint
}

func NewLowerEqual(lhs, rhs core.VarIntRange) *LowerEqual {
	return &LowerEqual{
		lhs: lhs,
		rhs: rhs,
	}
}

func (c *LowerEqual) Init() bool {
	c.idempotent = true
	c.lhs.WatchBounds(c)
	c.rhs.WatchBounds(c)
	return c.Propagate()
}

func (leq *LowerEqual) Propagate() bool {
	return leq.lhs.UpdateMax(leq.rhs.Max()) &&
		leq.rhs.UpdateMin(leq.lhs.Min())
}
