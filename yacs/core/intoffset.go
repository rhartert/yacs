package core

import (
	"fmt"
)

type IntVarOffsetView struct {
	ref    IntVar
	offset int
}

func Offset(x IntVar, offset int) IntVar {
	return &IntVarOffsetView{
		ref:    x,
		offset: offset,
	}
}

func (x *IntVarOffsetView) Size() int {
	return x.ref.Size()
}

func (x *IntVarOffsetView) IsAssigned() bool {
	return x.ref.IsAssigned()
}

func (x *IntVarOffsetView) Contains(v int) bool {
	return x.ref.Contains(v - x.offset)
}

func (x *IntVarOffsetView) Min() int {
	return x.ref.Min() + x.offset
}

func (x *IntVarOffsetView) Max() int {
	return x.ref.Max() + x.offset
}

func (x *IntVarOffsetView) Assign(v int) bool {
	return x.ref.Assign(v - x.offset)
}

func (x *IntVarOffsetView) Remove(v int) bool {
	return x.ref.Remove(v - x.offset)
}

func (x *IntVarOffsetView) WatchAssign(c Constraint) {
	x.ref.WatchAssign(c)
}

func (x *IntVarOffsetView) WatchBounds(c Constraint) {
	x.ref.WatchBounds(c)
}

func (x *IntVarOffsetView) WatchChange(c Constraint) {
	x.ref.WatchChange(c)
}

func (x *IntVarOffsetView) UpdateMin(v int) bool {
	return x.ref.UpdateMin(v - x.offset)
}

func (x *IntVarOffsetView) UpdateMax(v int) bool {
	return x.ref.UpdateMax(v - x.offset)
}

func (x *IntVarOffsetView) String() string {
	return fmt.Sprintf("offsetView(%d on %s)", x.offset, x.ref)
}
