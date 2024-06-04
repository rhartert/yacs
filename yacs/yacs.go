package yacs

import (
	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/core/constraints"
	"github.com/rhartert/yacs/yacs/core/rev"
	"github.com/rhartert/yacs/yacs/core/variables"
	"github.com/rhartert/yacs/yacs/search"
)

type Solver struct {
	Trail *rev.Trail
	core  *core.Core
	dfs   *search.DFSearch
}

func NewSover() *Solver {
	s := &Solver{Trail: &rev.Trail{}}
	s.core = core.NewState(s.Trail)
	s.dfs = &search.DFSearch{State: s.core}
	return s
}

func (s *Solver) VarBool() core.VarBool {
	x := variables.NewBoolVar(s.core)
	return x
}

func (s *Solver) VarIntSet(min int, max int) core.VarIntSet {
	x := variables.NewIntVarSet(s.core, min, max)
	return x
}

func (s *Solver) VarIntSetFromValues(values []int) core.VarIntSet {
	x := variables.NewIntVarSetFromValues(s.core, values)
	return x
}

func (s *Solver) VarIntRange(min int, max int) core.VarIntRange {
	x := variables.NewIntVarRange(s.core, min, max)
	return x
}

func (s *Solver) Offset(x core.VarIntSet, offset int) core.VarIntSet {
	return variables.Offset(x, offset)
}

func (s *Solver) Add(c core.Constraint) bool {
	return s.core.AddConstraint(c)
}

func (s *Solver) OnSolution(action func()) {
	s.dfs.AddSolutionAction(action)
}

func (s *Solver) AllDiff(xs []core.VarIntSet) {
	c := constraints.AllDiff(s.core.Trail, xs)
	s.core.AddConstraint(c)
}

func (s *Solver) Solve(h search.Heuristic) {
	s.dfs.Search(h)
}
