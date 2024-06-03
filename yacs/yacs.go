package yacs

import (
	"github.com/rhartert/queues"
	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/core/rev"
	"github.com/rhartert/yacs/yacs/search"
)

type Solver struct {
	core *core.Core
	dfs  *search.DFSearch

	vars []core.IntVar
}

func NewSover() *Solver {
	s := &Solver{
		core: &core.Core{
			PropagQueue: queues.New[core.Constraint](),
			Trail:       &rev.Trail{},
		},
	}

	s.dfs = &search.DFSearch{
		State: s.core,
	}

	return s
}

func (s *Solver) IntVar(min int, max int) core.IntVar {
	x := core.NewIntVar(s.core, min, max)
	s.vars = append(s.vars, x)
	return x
}

func (s *Solver) Add(c core.Constraint) bool {
	return s.core.AddConstraint(c)
}

func (s *Solver) OnSolution(action func()) {
	s.dfs.AddSolutionAction(action)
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
