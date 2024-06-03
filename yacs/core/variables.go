package core

import (
	"github.com/rhartert/yacs/yacs/rev"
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
	min      rev.Rev[int]
	max      rev.Rev[int]
	watchers []Constraint
}

func NewIntVar(core *Core, min int, max int) IntVar {
	return &intVar{
		core:     core,
		initMin:  min,
		initMax:  max,
		min:      rev.New(core.Trail, min),
		max:      rev.New(core.Trail, max),
		watchers: make([]Constraint, 8),
	}
}

func (x *intVar) IsAssigned() bool {
	return x.min.Value() == x.max.Value()
}

func (x *intVar) Min() int {
	return x.min.Value()
}

func (x *intVar) Max() int {
	return x.max.Value()
}

func (x *intVar) Size() int {
	return x.max.Value() - x.min.Value() + 1
}

func (x *intVar) UpdateMin(v int) bool {
	if v > x.max.Value() {
		return false
	}
	x.min.Set(max(x.min.Value(), v))
	return true
}

func (x *intVar) UpdateMax(v int) bool {
	if v < x.min.Value() {
		return false
	}
	x.max.Set(min(x.max.Value(), v))
	return true
}

func (x *intVar) Assign(v int) bool {
	return x.UpdateMin(v) && x.UpdateMax(v)
}

func (x *intVar) Watch(c Constraint) {
	x.watchers = append(x.watchers, c)
}
