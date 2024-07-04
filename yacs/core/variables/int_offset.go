package variables

import (
	"fmt"

	"github.com/rhartert/yacs/yacs/core"
)

type IntVarOffsetView struct {
	ref    core.VarIntSet
	offset int

	deltaBuffer []int
}

func Offset(x core.VarIntSet, offset int) core.VarIntSet {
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

func (x *IntVarOffsetView) Delta(oldSize int, outDelta *[]int) {
	x.ref.Delta(oldSize, outDelta)
	for i, v := range *outDelta {
		(*outDelta)[i] = v + x.offset
	}
}

func (x *IntVarOffsetView) Assign(v int) bool {
	return x.ref.Assign(v - x.offset)
}

func (x *IntVarOffsetView) Remove(v int) bool {
	return x.ref.Remove(v - x.offset)
}

func (x *IntVarOffsetView) WatchAssign(c core.Constraint) {
	x.ref.WatchAssign(c)
}

func (x *IntVarOffsetView) WatchBounds(c core.Constraint) {
	x.ref.WatchBounds(c)
}

func (x *IntVarOffsetView) WatchRemove(c core.Constraint) {
	x.ref.WatchRemove(c)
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
