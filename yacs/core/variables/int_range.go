package variables

import (
	"fmt"

	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/core/rev"
)

type intVarRange struct {
	core           *core.Core
	initMin        int
	initMax        int
	minR           rev.R[int]
	maxR           rev.R[int]
	watchersAssign []core.Constraint
	watchersBounds []core.Constraint
}

func NewIntVarRange(c *core.Core, min int, max int) core.VarIntRange {
	return &intVarRange{
		core:           c,
		initMin:        min,
		initMax:        max,
		minR:           rev.NewR(c.Trail, min),
		maxR:           rev.NewR(c.Trail, max),
		watchersAssign: make([]core.Constraint, 0, 8),
		watchersBounds: make([]core.Constraint, 0, 8),
	}
}

func (x *intVarRange) IsAssigned() bool {
	return x.minR.Value() == x.maxR.Value()
}

func (x *intVarRange) Min() int {
	return x.minR.Value()
}

func (x *intVarRange) Max() int {
	return x.maxR.Value()
}

func (x *intVarRange) Size() int {
	return x.maxR.Value() - x.minR.Value() + 1
}

func (x *intVarRange) Contains(v int) bool {
	return x.minR.Value() <= v && v <= x.maxR.Value()
}

func (x *intVarRange) UpdateMin(v int) bool {
	if v <= x.minR.Value() {
		return true
	}

	max := x.maxR.Value()
	if v > max {
		return false
	}

	x.minR.Set(v)
	if v == max {
		x.enqueueAssign()
	}
	x.enqueueBounds()
	return true
}

func (x *intVarRange) UpdateMax(v int) bool {
	if v >= x.maxR.Value() {
		return true
	}

	min := x.minR.Value()
	if v < min {
		return false
	}

	x.maxR.Set(v)
	if v == min {
		x.enqueueAssign()
	}
	x.enqueueBounds()
	return true
}

func (x *intVarRange) Assign(v int) bool {
	return x.UpdateMin(v) && x.UpdateMax(v)
}

func (x *intVarRange) WatchAssign(c core.Constraint) {
	x.watchersAssign = append(x.watchersAssign, c)
}

func (x *intVarRange) WatchBounds(c core.Constraint) {
	x.watchersBounds = append(x.watchersBounds, c)
}

func (x *intVarRange) String() string {
	min := x.Min()
	max := x.Max()
	if min == max {
		return fmt.Sprintf("[%d]", min)
	} else {
		return fmt.Sprintf("[%d..%d]", min, max)
	}
}

func (x *intVarRange) enqueueAssign() {
	for _, w := range x.watchersAssign {
		x.core.Enqueue(w)
	}
}

func (x *intVarRange) enqueueBounds() {
	for _, w := range x.watchersBounds {
		x.core.Enqueue(w)
	}
}
