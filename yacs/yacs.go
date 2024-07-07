package yacs

import (
	"math"

	"github.com/rhartert/yacs/yacs/constraints"
	"github.com/rhartert/yacs/yacs/core"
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

func (s *Solver) Table(xs []core.VarIntSet, table [][]int) {
	c := constraints.NewCTable(s.core.Trail, xs, table)
	s.core.AddConstraint(c)
}

func (s *Solver) SumWithTotal(terms []core.VarIntRange, total core.VarIntRange) {
	c := constraints.NewSumBC(s.Trail, terms, total)
	s.core.AddConstraint(c)
}

func (s *Solver) Sum(terms []core.VarIntRange) core.VarIntRange {
	minVal := math.MaxInt
	maxVal := math.MinInt
	for _, x := range terms {
		minVal = min(minVal, x.Min())
		maxVal = max(maxVal, x.Max())
	}
	total := variables.NewIntVarRange(s.core, minVal, maxVal)
	s.SumWithTotal(terms, total)
	return total
}

func (s *Solver) LowerEqual(lhs core.VarIntRange, rhs core.VarIntRange) {
	c := constraints.NewLowerEqual(lhs, rhs)
	s.core.AddConstraint(c)
}

func (s *Solver) SolveOne(h search.Heuristic) search.Stats {
	return s.dfs.Search(h, func(stats search.Stats) bool {
		return stats.Solutions == 1
	})
}

func noStop(_ search.Stats) bool {
	return false
}

func (s *Solver) Maximize(h search.Heuristic, obj core.VarIntRange) search.Stats {
	s.core.Objective = core.Objective{
		Obj:      obj,
		Best:     obj.Min(),
		Minimize: false,
	}
	return s.Solve(h)
}

func (s *Solver) Minimize(h search.Heuristic, obj core.VarIntRange) search.Stats {
	s.core.Objective = core.Objective{
		Obj:      obj,
		Best:     obj.Max(),
		Minimize: true,
	}
	return s.Solve(h)
}

func (s *Solver) Solve(h search.Heuristic) search.Stats {
	return s.dfs.Search(h, noStop)
}
