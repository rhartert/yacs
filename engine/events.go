package engine

import "time"

// Status represents the outcome of a Solve call.
type Status uint8

const (
	// Unknown indicates search stopped before proving satisfiability or
	// unsatisfiability (e.g., timeout or conflict limit reached).
	Unknown Status = iota
	// Satisfiable indicates a feasible (or optimal) solution was found.
	Satisfiable
	// Unsatisfiable indicates no solution exists.
	Unsatisfiable
)

// String returns the canonical lowercase name of s.
func (s Status) String() string {
	switch s {
	case Satisfiable:
		return "satisfiable"
	case Unsatisfiable:
		return "unsatisfiable"
	default:
		return "unknown"
	}
}

// EventKind identifies the type of search event emitted via Options.OnEvent.
type EventKind uint8

const (
	// EventStart is emitted when Solve begins, before the main search loop.
	EventStart EventKind = iota
	// EventProgress is emitted periodically during search.
	EventProgress
	// EventSolution is emitted whenever a new solution is found.
	EventSolution
	// EventRestart is emitted when search backtracks to level 0 for a restart.
	EventRestart
	// EventReduceDB is emitted after learned nogood database reduction.
	EventReduceDB
	// EventFinish is emitted when Solve completes.
	EventFinish
)

// String returns a short canonical name for k.
func (k EventKind) String() string {
	switch k {
	case EventStart:
		return "start"
	case EventProgress:
		return "progress"
	case EventSolution:
		return "solution"
	case EventRestart:
		return "restart"
	case EventReduceDB:
		return "reduce_db"
	case EventFinish:
		return "finish"
	default:
		return "unknown"
	}
}

// Statistics aggregates cumulative counters tracked during search.
type Statistics struct {
	Propagations     uint64
	Conflicts        uint64
	Decisions        uint64
	Restarts         uint64
	Solutions        uint64
	LearnedNogoods   uint64
	RemovedNogoods   uint64
	TotalCoreLBD     uint64
	AvgConflictLevel EMA
}

// SearchEvent is a format-free snapshot of solver telemetry emitted during search.
type SearchEvent struct {
	Kind             EventKind
	Status           Status // populated on EventFinish; Unknown on intermediate events
	Elapsed          time.Duration
	Variables        int
	Propagators      int
	LearnedNogoods   int
	CoreNogoods      int
	Conflicts        uint64
	Propagations     uint64
	Decisions        uint64
	Restarts         uint64
	Solutions        uint64
	Objective        int32
	HasObjective     bool
	MeanCoreLBD      float64
	AvgConflictLevel float64
}
