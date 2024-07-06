package rcpsp

import (
	"github.com/rhartert/yacs/yacs"
	"github.com/rhartert/yacs/yacs/core"
)

type instance struct {
	nTasks       int
	nResources   int
	durations    []int
	consumptions [][]int // resource, tasks
	precedences  [][]int // A -> B
}

func solve(inst instance) {

	solver := yacs.NewSover()

	horizon := 0
	for i := range inst.nTasks {
		horizon += inst.durations[i]
	}

	starts := make([]core.VarIntSet, inst.nTasks)
	ends := make([]core.VarIntSet, inst.nTasks)

	for i := range inst.nTasks {
		starts[i] = solver.VarIntSet(0, horizon)
		ends[i] = solver.Offset(starts[i], inst.durations[i])
	}

	for _, p := range inst.precedences {
		solver.LowerEqual(ends[p[0]], starts[p[1]])
	}

	tasks := make([]int, 0, inst.nTasks)
	for r := range inst.nResources {
		tasks = tasks[:0]
		for i, c := range inst.consumptions[r] {
			if c != 0 {
				tasks = append(tasks, i)
			}
		}

		// if start <= t < end: usage == 4

		// Create cumulative
	}

}
