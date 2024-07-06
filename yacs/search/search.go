package search

import "fmt"

type Decision interface {
	Apply() bool
}

type Heuristic interface {
	NextDecisions() []Decision
}

type State interface {
	NewLevel()
	UndoLevel()
	UndoAll()
	Propagate() bool
}

type DFSearch struct {
	State       State
	decisions   [][]Decision
	solutionFns []func()
}

func (dfs *DFSearch) pushDecisions(h Heuristic) bool {
	ds := h.NextDecisions()
	if len(ds) == 0 {
		return false
	}
	dfs.decisions = append(dfs.decisions, ds)
	return true
}

func (dfs *DFSearch) solutionActions() {
	for _, a := range dfs.solutionFns {
		a()
	}
}

func (dfs *DFSearch) AddSolutionAction(action func()) {
	dfs.solutionFns = append(dfs.solutionFns, action)
}

type Stats struct {
	Nodes     int
	Conflicts int
	Solutions int
}

func (dfs *DFSearch) Search(h Heuristic, maxSols int) (stats Stats) {

	if !dfs.State.Propagate() { // root is a failed node
		stats.Conflicts++
		return
	}

	if !dfs.pushDecisions(h) { // no child node
		stats.Solutions++
		dfs.solutionActions()
		return
	}

	for len(dfs.decisions) != 0 {
		// Get next decision to apply.
		ds := dfs.decisions[len(dfs.decisions)-1]

		if len(ds) == 0 {
			dfs.decisions = dfs.decisions[:len(dfs.decisions)-1]
			dfs.State.UndoLevel()
			continue
		}

		d := ds[0]
		dfs.decisions[len(dfs.decisions)-1] = ds[1:]

		// Save the current state before applying the decision.
		dfs.State.NewLevel()
		stats.Nodes++
		if stats.Nodes%100000 == 0 {
			fmt.Println(stats)
		}

		if !d.Apply() || !dfs.State.Propagate() { // failed node
			stats.Conflicts++
			dfs.State.UndoLevel()
			continue
		}

		if !dfs.pushDecisions(h) { // no child node
			stats.Solutions++
			dfs.solutionActions()
			if maxSols != -1 && stats.Solutions == maxSols {
				break // stop search
			}

			dfs.State.UndoLevel()
			continue
		}
	}

	dfs.State.UndoAll()
	dfs.decisions = dfs.decisions[:0]

	return
}
