package variables

import (
	"fmt"

	"github.com/rhartert/yacs/yacs/core"
)

type intSingletonVar int

func NewBoolSingletonVar(b bool) core.VarBool {
	if b {
		x := intSingletonVar(1)
		return &x
	} else {
		x := intSingletonVar(0)
		return &x
	}
}

func NewIntSingletonVar(v int) core.VarIntSet {
	x := intSingletonVar(v)
	return &x
}

func (x *intSingletonVar) Size() int {
	return 1
}

func (x *intSingletonVar) IsAssigned() bool {
	return true
}

func (x *intSingletonVar) IsTrue() bool {
	return *x == 1
}

func (x *intSingletonVar) IsFalse() bool {
	return *x == 0
}

func (x *intSingletonVar) Contains(v int) bool {
	return *x == intSingletonVar(v)
}

func (x *intSingletonVar) Min() int {
	return int(*x)
}

func (x *intSingletonVar) Max() int {
	return int(*x)
}

func (x *intSingletonVar) Delta(oldSize int, outDelta *[]int) {
	return
}

func (x *intSingletonVar) Assign(v int) bool {
	return *x == intSingletonVar(v)
}

func (x *intSingletonVar) AssignTrue() bool {
	return x.Assign(1)
}

func (x *intSingletonVar) AssignFalse() bool {
	return x.Assign(0)
}

func (x *intSingletonVar) Remove(v int) bool {
	return *x != intSingletonVar(v)
}

func (x *intSingletonVar) UpdateMin(v int) bool {
	return intSingletonVar(v) <= *x
}

func (x *intSingletonVar) UpdateMax(v int) bool {
	return *x <= intSingletonVar(v)
}

func (x *intSingletonVar) String() string {
	return fmt.Sprintf("{%d}", *x)
}

// No need to do anything in these functions as the variable's domain will
// never change.
func (x *intSingletonVar) WatchAssign(_ core.Constraint) {}
func (x *intSingletonVar) WatchBounds(_ core.Constraint) {}
func (x *intSingletonVar) WatchRemove(_ core.Constraint) {}
