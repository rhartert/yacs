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

// Options configures Solver search heuristics, resource limits, and telemetry.
type Options struct {
	VariableDecay float64
	NogoodDecay   float64
	// MaxConflicts limits total search conflicts; negative values disable the limit.
	MaxConflicts int64
	// Timeout limits wall-clock solve duration; negative values disable the limit.
	Timeout     time.Duration
	PhaseSaving bool
	// UseCPIP enables Conflict-Driven Predicate Inference Propagation, stopping
	// conflict analysis early when a single-variable predicate set will propagate
	// at the backtrack level (otherwise standard 1UIP resolution is used).
	UseCPIP bool
	OnEvent func(SearchEvent)

	// ConflictBeforeReduce is the conflict budget before the first nogood DB
	// reduction. If 0, DefaultOptions.ConflictBeforeReduce is used.
	ConflictBeforeReduce uint64

	// ConflictBeforeReduceInc is added to the nogood DB reduction budget after
	// each reduction. If 0, DefaultOptions.ConflictBeforeReduceInc is used.
	ConflictBeforeReduceInc uint64

	// InitialRestartConflicts is the conflict budget before the first restart.
	// If 0, DefaultOptions.InitialRestartConflicts is used.
	InitialRestartConflicts uint64

	// RestartConflictsInc is added to the restart conflict budget after each
	// restart. A value of 0 keeps a fixed restart interval.
	RestartConflictsInc uint64
}

// DefaultOptions provides standard CDCL/LCG defaults.
var DefaultOptions = Options{
	VariableDecay:           0.95,
	NogoodDecay:             0.999,
	MaxConflicts:            -1,
	Timeout:                 -1,
	PhaseSaving:             true,
	UseCPIP:                 true,
	ConflictBeforeReduce:    20000,
	ConflictBeforeReduceInc: 20000,
	InitialRestartConflicts: 100,
	RestartConflictsInc:     1000,
}
