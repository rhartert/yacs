package search

import (
	"math"

	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/core/rev"
)

type BinaryVarVal struct {
	vars  []core.VarIntSet
	varFn func(int) int
	valFn func(int) int

	unassigned   []int
	nUnassignedR rev.R[int]
}

func NewBinaryIntSet(trail *rev.Trail, vars []core.VarIntSet, varFn func(int) int, valFn func(int) int) *BinaryVarVal {
	bvv := &BinaryVarVal{
		vars:         make([]core.VarIntSet, len(vars)),
		unassigned:   make([]int, len(vars)),
		nUnassignedR: rev.NewR(trail, len(vars)),
		varFn:        varFn,
		valFn:        valFn,
	}

	for i, v := range vars {
		bvv.unassigned[i] = i
		bvv.vars[i] = v
	}

	return bvv
}

type decision struct {
	varID  int
	x      core.VarIntSet
	v      int
	assign bool
}

func (d *decision) Apply() bool {
	if d.assign {
		return d.x.Assign(d.v)
	} else {
		return d.x.Remove(d.v)
	}
}

func (bvv *BinaryVarVal) NextDecisions() []Decision {
	varID := bvv.selectVar()
	if varID == -1 {
		return nil
	}

	x := bvv.vars[varID]
	v := bvv.valFn(varID)

	return []Decision{
		&decision{varID, x, v, true},
		&decision{varID, x, v, false},
	}
}

func (bvv *BinaryVarVal) selectVar() int {
	minID := -1
	minCost := math.MaxInt
	nUnassigned := bvv.nUnassignedR.Value()

	for i := nUnassigned - 1; i >= 0; i-- {
		varID := bvv.unassigned[i]

		if bvv.vars[varID].IsAssigned() {
			nUnassigned--
			bvv.unassigned[i] = bvv.unassigned[nUnassigned]
			bvv.unassigned[nUnassigned] = varID
			continue
		}

		cost := bvv.varFn(varID)
		if cost > minCost || minCost == cost && varID > minID {
			continue
		}
		minID = varID
		minCost = cost
	}

	bvv.nUnassignedR.Set(nUnassigned)
	return minID
}
