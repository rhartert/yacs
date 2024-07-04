package variables

import (
	"fmt"

	"github.com/rhartert/yacs/yacs/core"
)

type IntVarCoeffView struct {
	ref   core.VarIntSet
	coeff int
}

func Coeff(x core.VarIntSet, coeff int) core.VarIntSet {
	if coeff == 0 {
		return NewIntSingletonVar(0)
	}
	return &IntVarCoeffView{
		ref:   x,
		coeff: coeff,
	}
}

func (x *IntVarCoeffView) Size() int {
	return x.ref.Size()
}

func (x *IntVarCoeffView) IsAssigned() bool {
	return x.ref.IsAssigned()
}

func (x *IntVarCoeffView) Contains(v int) bool {
	if v%x.coeff != 0 {
		return false
	}
	return x.ref.Contains(v / x.coeff)
}

func (x *IntVarCoeffView) Min() int {
	if x.coeff < 0 {
		return x.ref.Max() * x.coeff
	} else {
		return x.ref.Min() * x.coeff
	}
}

func (x *IntVarCoeffView) Max() int {
	if x.coeff < 0 {
		return x.ref.Min() * x.coeff
	} else {
		return x.ref.Max() * x.coeff
	}
}

func (x *IntVarCoeffView) Delta(oldSize int, outDelta *[]int) {
	x.ref.Delta(oldSize, outDelta)
	for i, v := range *outDelta {
		(*outDelta)[i] = v * x.coeff
	}
}

func (x *IntVarCoeffView) Assign(v int) bool {
	if v%x.coeff != 0 {
		return false
	}
	return x.ref.Assign(v / x.coeff)
}

func (x *IntVarCoeffView) Remove(v int) bool {
	if v%x.coeff != 0 {
		return true
	}
	return x.ref.Remove(v / x.coeff)
}

func (x *IntVarCoeffView) WatchAssign(c core.Constraint) {
	x.ref.WatchAssign(c)
}

func (x *IntVarCoeffView) WatchBounds(c core.Constraint) {
	x.ref.WatchBounds(c)
}

func (x *IntVarCoeffView) WatchRemove(c core.Constraint) {
	x.ref.WatchRemove(c)
}

func (x *IntVarCoeffView) UpdateMin(v int) bool {
	if x.coeff < 0 {
		return x.ref.UpdateMax(v / x.coeff)
	}

	newMin := v / x.coeff
	if v%x.coeff != 0 {
		newMin++
	}
	return x.ref.UpdateMin(newMin)
}

func (x *IntVarCoeffView) UpdateMax(v int) bool {
	if x.coeff > 0 {
		x.ref.UpdateMax(v / x.coeff)
	}

	newMin := v / x.coeff
	if v%x.coeff != 0 {
		newMin++
	}
	return x.ref.UpdateMin(newMin)
}

func (x *IntVarCoeffView) String() string {
	return fmt.Sprintf("coeffView(%d on %s)", x.coeff, x.ref)
}
