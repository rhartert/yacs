package constraints

import (
	"slices"

	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/core/rev"
)

type AllDiffFC struct {
	unassigned []core.VarIntSet
	sizeR      rev.R[int]

	baseConstraint
}

func AllDiff(trail *rev.Trail, xs []core.VarIntSet) core.Constraint {
	return &AllDiffFC{
		unassigned: slices.Clone(xs),
		sizeR:      rev.NewR(trail, len(xs)),
	}
}

func (c *AllDiffFC) Init() bool {
	c.idempotent = true
	for _, x := range c.unassigned {
		x.WatchAssign(c)
	}

	return c.Propagate()
}

func (c *AllDiffFC) Propagate() bool {
	size := c.sizeR.Value()

	for {
		found := false
		for i := size - 1; i >= 0; i-- {
			x := c.unassigned[i]
			if !x.IsAssigned() {
				continue
			}

			// Remove the assigned value from the domain of all non-assigned
			// variables.
			v := x.Min()
			for j := 0; j < size; j++ {
				if j != i {
					if !c.unassigned[j].Remove(v) {
						return false
					}
					found = true
				}
			}

			// Remove the assigned variable from the set of unassigned
			// variables.
			size--
			c.unassigned[i] = c.unassigned[size]
			c.unassigned[size] = x
		}

		if !found {
			break
		}
	}

	c.sizeR.Set(size)
	return true
}
