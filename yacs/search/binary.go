package search

import (
	"math"

	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/rev"
)

type BinaryVarVal struct {
	vars  []core.IntVar
	varFn func(int) int
	valFn func(int) int

	unassigned   []int
	nUnassignedT rev.Rev[int]

	buf []Decision
}

func NewBinary(trail rev.Trail, vars []core.IntVar, varFn func(int) int, valFn func(int) int) *BinaryVarVal {
	bvv := &BinaryVarVal{
		vars:         make([]core.IntVar, len(vars)),
		unassigned:   make([]int, len(vars)),
		nUnassignedT: rev.New(trail, len(vars)),
		varFn:        varFn,
		valFn:        valFn,
		buf:          make([]Decision, 2),
	}

	for i, v := range vars {
		bvv.unassigned[i] = i
		bvv.vars[i] = v
	}

	return bvv
}

type decision struct {
	x      core.IntVar
	v      int
	assign bool
}

func (d *decision) Apply() bool {
	if d.assign {
		return d.x.Assign(d.v)
	} else {
		return d.x.UpdateMin(d.v + 1)
	}
}

func (bvv *BinaryVarVal) NextDecisions() []Decision {
	varID := bvv.selectVar()
	if varID == -1 {
		return nil
	}

	x := bvv.vars[varID]
	v := bvv.valFn(varID)
	bvv.buf[0] = &decision{x, v, true}
	bvv.buf[1] = &decision{x, v, false}

	return bvv.buf
}

func (bvv *BinaryVarVal) selectVar() int {
	minID := -1
	minCost := math.MaxInt
	nUnassigned := bvv.nUnassignedT.Value()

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

	bvv.nUnassignedT.Set(nUnassigned)
	return minID
}
