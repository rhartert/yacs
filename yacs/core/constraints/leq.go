package constraints

import "github.com/rhartert/yacs/yacs/core"

// LowerEqual: lhs <= rhs + offset
type LowerEqual struct {
	lhs    core.IntVar
	rhs    core.IntVar
	offset int
}

func (leq *LowerEqual) Init() bool {
	return leq.Propagate()
}

func (leq *LowerEqual) Propagate() bool {
	return leq.lhs.UpdateMax(leq.rhs.Max()+leq.offset) &&
		leq.rhs.UpdateMin(leq.lhs.Min()-leq.offset)
}
