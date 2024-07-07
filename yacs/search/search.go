package search

import (
	"time"
)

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
	TightenObjective()
}

type DFSearch struct {
	State       State
	decisions   [][]Decision
	solutionFns []func()

	stats      Stats
	printCount int
	startTime  time.Time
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

func (dfs *DFSearch) Search(h Heuristic, stopFn func(stats Stats) bool) Stats {
	// Reset seach
	dfs.printCount = 0
	dfs.startTime = time.Now()
	dfs.stats = Stats{}

	if !dfs.State.Propagate() { // root is a failed node
		dfs.stats.Conflicts++
		return dfs.stats
	}

	if !dfs.pushDecisions(h) { // no child node
		dfs.stats.Solutions++
		dfs.solutionActions()
		return dfs.stats
	}

	for len(dfs.decisions) != 0 && !stopFn(dfs.stats) {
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
		dfs.stats.Nodes++

		if !d.Apply() || !dfs.State.Propagate() { // failed node
			dfs.stats.Conflicts++
			dfs.State.UndoLevel()
			continue
		}

		if !dfs.pushDecisions(h) { // no child node
			dfs.stats.Solutions++
			dfs.solutionActions()
			dfs.State.TightenObjective()
			dfs.State.UndoLevel()
			continue
		}
	}

	dfs.State.UndoAll()
	dfs.decisions = dfs.decisions[:0]

	return dfs.stats
}
