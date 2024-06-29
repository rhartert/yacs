package constraints

import (
	"slices"

	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/core/rev"
)

type SumBC struct {
	sum      core.VarIntRange
	assigned []core.VarIntRange
	sizeR    rev.R[int]
	totalR   rev.R[int]

	baseConstraint
}

func NewSumBC(trail *rev.Trail, terms []core.VarIntRange, sum core.VarIntRange) *SumBC {
	c := &SumBC{
		sum:      sum,
		assigned: slices.Clone(terms),
		sizeR:    rev.NewR(trail, 0),
		totalR:   rev.NewR(trail, 0),
	}
	return c
}

func (c *SumBC) Init() bool {
	if !c.sum.IsAssigned() {
		c.sum.WatchBounds(c)
	}
	for _, x := range c.assigned {
		if !x.IsAssigned() {
			x.WatchBounds(c)
		}
	}
	return c.Propagate()
}

func (c *SumBC) Propagate() bool {
	size := c.sizeR.Value()
	total := c.totalR.Value()
	sumMin := 0
	sumMax := 0

	for i := size; i < len(c.assigned); i++ {
		x := c.assigned[i]
		if !x.IsAssigned() {
			sumMin += x.Min()
			sumMax += x.Max()
		} else {
			total += x.Min()
			c.assigned[i] = c.assigned[size]
			c.assigned[size] = x
			size++
		}
	}

	sumMin += total
	sumMax += total

	if !c.sum.UpdateMin(sumMin) {
		return false
	}
	if !c.sum.UpdateMax(sumMax) {
		return false
	}

	for i := size; i < len(c.assigned); i++ {
		x := c.assigned[i]
		if !x.UpdateMin(c.sum.Min() - sumMax + x.Max()) {
			return false
		}
		if !x.UpdateMax(c.sum.Max() - sumMin + x.Min()) {
			return false
		}
	}

	c.totalR.Set(total)
	c.sizeR.Set(size)
	return true
}
