package constraints

import (
	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/core/rev"
)

type CTable struct {
	baseConstraint

	vars       []core.VarIntSet
	lastSizesR []rev.R[int]
	tuples     [][]int
	tableR     rev.SparseBitset
	supports   [][][]uint64
	residues   [][]int

	sVal []int
	sSup []int

	delta []int
}

func NewCTable(trail *rev.Trail, vars []core.VarIntSet, tuples [][]int) *CTable {
	c := &CTable{
		vars:       vars,
		lastSizesR: make([]rev.R[int], len(vars)),
		tuples:     tuples,
		tableR:     *rev.NewSparseBitset(trail, len(tuples)),
		supports:   make([][][]uint64, len(vars)),
		residues:   make([][]int, len(vars)),
		sVal:       make([]int, 0, len(vars)),
		sSup:       make([]int, 0, len(vars)),
	}

	for i := 0; i < len(vars); i++ {
		c.lastSizesR[i] = rev.NewR(trail, vars[i].Size())
	}

	for i, x := range vars {
		c.supports[i] = make([][]uint64, x.Max()-x.Min()+1)
		c.residues[i] = make([]int, x.Max()-x.Min()+1)
		for v := x.Min(); v <= x.Max(); v++ {
			if x.Contains(v) {
				c.supports[i][v] = supportMask(i, v, c.tuples)
				c.residues[i][v] = 0
			}
		}
	}

	return c
}

func supportMask(col int, v int, table [][]int) []uint64 {
	n := (len(table) + 63) / 64 // ceiling div
	mask := make([]uint64, n)
	for row := 0; row < len(table); row++ {
		w := row / 64
		offset := row - w*64
		if table[row][col] == v {
			mask[w] |= 1 << offset
		}
	}
	return mask
}

func (c *CTable) Init() bool {
	c.idempotent = false
	for _, x := range c.vars {
		x.WatchAssign(c)
	}

	// Initiatilize the table.
	c.sVal = c.sVal[:0]
	for i := range c.vars {
		c.sVal = append(c.sVal, i)
	}
	c.updateTable()

	return c.Propagate()
}

func (c *CTable) Propagate() bool {
	c.sVal = c.sVal[:0]
	for i, x := range c.vars {
		if s := x.Size(); s != c.lastSizesR[i].Value() {
			c.sVal = append(c.sVal, i)
		}
	}

	c.updateTable()
	if c.tableR.IsEmpty() {
		return false
	}

	c.sSup = c.sSup[:0]
	for i, x := range c.vars {
		c.lastSizesR[i].Set(x.Size())
		if x.Size() != 1 {
			c.sSup = append(c.sSup, i)
		}
	}

	return c.filter()
}

func (c *CTable) updateTable() {
	for _, i := range c.sVal {
		c.tableR.ClearMask()
		c.vars[i].Delta(c.lastSizesR[i].Value(), &c.delta)
		for _, v := range c.delta {
			c.tableR.AddToMask(c.supports[i][v])
		}
		c.tableR.ReverseMask()
		c.tableR.IntersectMask()
		if c.tableR.IsEmpty() {
			return
		}
	}
}

func (c *CTable) filter() bool {
	for _, i := range c.sSup {
		x := c.vars[i]

		for v := x.Min(); v <= x.Max(); v++ { // replace with iterator
			if !x.Contains(v) {
				continue
			}

			t := c.residues[i][v]
			if c.tableR.Word(t)&c.supports[i][v][t] != 0 {
				continue
			}

			t = c.tableR.FindIntersect(c.supports[i][v])
			if t != -1 {
				c.residues[i][v] = t
				continue
			}

			if !x.Remove(v) {
				return false
			}
		}
	}

	return true
}
