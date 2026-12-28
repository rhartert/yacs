package engine

import "time"

// Options configures Solver search heuristics, resource limits, and telemetry.
type Options struct {
	VariableDecay float64
	NogoodDecay   float64
	// MaxConflicts limits total search conflicts; values <= 0 disable the limit.
	MaxConflicts int64
	// Timeout limits wall-clock solve duration; values <= 0 disable the limit.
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

	// DisableRestarts turns off periodic conflict-budget restarts so search
	// follows the brancher's decision order with 1UIP/CPIP clause learning and
	// backjumping (suitable for static/fixed search such as MiniZinc FD).
	DisableRestarts bool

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

func resolveOptions(opts ...Options) Options {
	if len(opts) == 0 {
		return DefaultOptions
	}
	cfg := opts[0]
	if cfg.VariableDecay <= 0 || cfg.VariableDecay >= 1 {
		cfg.VariableDecay = DefaultOptions.VariableDecay
	}
	if cfg.NogoodDecay <= 0 || cfg.NogoodDecay >= 1 {
		cfg.NogoodDecay = DefaultOptions.NogoodDecay
	}
	if cfg.ConflictBeforeReduce == 0 {
		cfg.ConflictBeforeReduce = DefaultOptions.ConflictBeforeReduce
	}
	if cfg.ConflictBeforeReduceInc == 0 {
		cfg.ConflictBeforeReduceInc = DefaultOptions.ConflictBeforeReduceInc
	}
	if cfg.InitialRestartConflicts == 0 {
		cfg.InitialRestartConflicts = DefaultOptions.InitialRestartConflicts
	}
	return cfg
}
