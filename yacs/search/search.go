package search

type Decision interface {
	Apply() bool
}

type Heuristic interface {
	NextDecisions() []Decision
}

type State interface {
	NewLevel()
	UndoLevel()
	Propagate() bool
}

type DFSearch struct {
	state     State
	decisions []Decision
}

func (dfs *DFSearch) pushDecisions(h Heuristic) bool {
	ds := h.NextDecisions()
	for i := len(ds) - 1; i >= 0; i-- {
		dfs.decisions = append(dfs.decisions, ds[i])
	}
	return len(ds) != 0
}

func (dfs *DFSearch) Search(h Heuristic) {

	if !dfs.state.Propagate() {
		// No solution at root
		return
	}

	// Get first decisions
	if !dfs.pushDecisions(h) {
		// The root is a leaf.
		return
	}

	for len(dfs.decisions) != 0 {
		// Get next decision to apply.
		d := dfs.decisions[len(dfs.decisions)-1]
		dfs.decisions = dfs.decisions[:len(dfs.decisions)-1]

		// Save the current state before applying the decision.
		dfs.state.NewLevel()

		if !d.Apply() || !dfs.state.Propagate() {
			// Failed node.
			dfs.state.UndoLevel()
			continue
		}

		if !dfs.pushDecisions(h) {
			// Solution found.
			dfs.state.UndoLevel()
			continue
		}
	}

	// Clear
	// clear trail
	// clear decisions
}
