package core

import (
	"fmt"

	"github.com/rhartert/yacs/yacs/core/rev"
)

type IntVar interface {
	IsAssigned() bool
	Min() int
	Max() int
	Size() int
	UpdateMin(v int) bool
	UpdateMax(v int) bool
	Assign(v int) bool
	Watch(c Constraint)
}

type intVar struct {
	core     *Core
	initMin  int
	initMax  int
	minR     rev.R[int]
	maxR     rev.R[int]
	watchers []Constraint
}

func NewIntVar(core *Core, min int, max int) IntVar {
	return &intVar{
		core:     core,
		initMin:  min,
		initMax:  max,
		minR:     rev.NewR(core.Trail, min),
		maxR:     rev.NewR(core.Trail, max),
		watchers: make([]Constraint, 0, 8),
	}
}

func (x *intVar) IsAssigned() bool {
	return x.minR.Value() == x.maxR.Value()
}

func (x *intVar) Min() int {
	return x.minR.Value()
}

func (x *intVar) Max() int {
	return x.maxR.Value()
}

func (x *intVar) Size() int {
	return x.maxR.Value() - x.minR.Value() + 1
}

func (x *intVar) UpdateMin(v int) bool {
	if v > x.maxR.Value() {
		return false
	}
	x.minR.Set(max(x.minR.Value(), v))

	for _, w := range x.watchers {
		x.core.Enqueue(w)
	}

	return true
}

func (x *intVar) UpdateMax(v int) bool {
	if v < x.minR.Value() {
		return false
	}
	x.maxR.Set(min(x.maxR.Value(), v))

	for _, w := range x.watchers {
		x.core.Enqueue(w)
	}

	return true
}

func (x *intVar) Assign(v int) bool {
	return x.UpdateMin(v) && x.UpdateMax(v)
}

func (x *intVar) Watch(c Constraint) {
	x.watchers = append(x.watchers, c)
}

func (x *intVar) String() string {
	min := x.Min()
	max := x.Max()
	if min == max {
		return fmt.Sprintf("[%d]", min)
	} else {
		return fmt.Sprintf("[%d..%d]", min, max)
	}
}
