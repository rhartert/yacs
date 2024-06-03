package yacs

import (
	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/search"
)

type Solver struct {
	core *core.Core
	dfs  *search.DFSearch

	vars []core.IntVar
}

func NewSover() *Solver {
	return &Solver{
		core: &core.Core{},
		dfs:  &search.DFSearch{},
	}
}

func (s *Solver) IntVar(min int, max int) core.IntVar {
	x := core.NewIntVar(s.core, min, max)
	s.vars = append(s.vars, x)
	return x
}

func (s *Solver) Add(c core.Constraint) bool {
	return s.core.AddConstraint(c)
}

func (s *Solver) Solve() {
	h := search.NewBinary(
		s.core.Trail,
		s.vars,
		func(i int) int { return s.vars[i].Size() },
		func(i int) int { return s.vars[i].Min() },
	)

	s.dfs.Search(h)
}
