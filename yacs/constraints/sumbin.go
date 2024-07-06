package constraints

import (
	"slices"

	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/core/rev"
)

type SumBinaryBC struct {
	sum   core.VarIntRange
	vars  []core.VarBool
	coefs []int

	unassigned   []int
	nUnassignedR rev.R[int]
	sumMinR      rev.R[int]

	baseConstraint
}

func NewSumBinaryBC(trail *rev.Trail, terms []core.VarBool, coefs []int, sum core.VarIntRange) *SumBinaryBC {
	c := &SumBinaryBC{
		sum:          sum,
		vars:         slices.Clone(terms),
		coefs:        coefs,
		unassigned:   make([]int, len(terms)),
		nUnassignedR: rev.NewR(trail, len(terms)),
		sumMinR:      rev.NewR(trail, 0),
	}

	for i := range c.unassigned {
		c.unassigned[i] = i
	}

	return c
}

func (c *SumBinaryBC) Init() bool {
	if !c.sum.IsAssigned() {
		c.sum.WatchBounds(c)
	}
	for _, x := range c.vars {
		if !x.IsAssigned() {
			x.WatchAssign(c)
		}
	}
	return c.Propagate()
}

func (c *SumBinaryBC) Propagate() bool {
	nUnassigned := c.nUnassignedR.Value()
	sumMin := c.sumMinR.Value()
	sumMax := sumMin

	for i := nUnassigned - 1; i >= 0; i-- {
		varID := c.unassigned[i]
		x := c.vars[varID]

		if !x.IsAssigned() {
			sumMax += c.coefs[varID]
			continue
		}
		if x.IsTrue() {
			sumMin += c.coefs[varID]
			sumMax += c.coefs[varID]
		}

		nUnassigned--
		c.unassigned[i] = c.unassigned[nUnassigned]
		c.unassigned[nUnassigned] = varID
	}

	if !c.sum.UpdateMin(sumMin) {
		return false
	}
	if !c.sum.UpdateMax(sumMax) {
		return false
	}

	for i := nUnassigned - 1; i >= 0; i-- {
		varID := c.unassigned[i]
		x := c.vars[varID]

		if sumMax-c.coefs[varID] < c.sum.Min() {
			if !x.AssignTrue() {
				return false
			}
		}

		if sumMin+c.coefs[varID] > c.sum.Max() {
			if !x.AssignFalse() {
				return false
			}
		}
	}

	c.sumMinR.Set(sumMin)
	c.nUnassignedR.Set(nUnassigned)
	return true
}
