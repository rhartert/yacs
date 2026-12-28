package engine

import (
	"testing"
	"time"
)

func TestDefaultOptionsAndResolveOptions(t *testing.T) {
	if DefaultOptions.VariableDecay <= 0 || DefaultOptions.VariableDecay >= 1 {
		t.Fatalf("invalid DefaultOptions.VariableDecay: %v", DefaultOptions.VariableDecay)
	}
	if DefaultOptions.NogoodDecay <= 0 || DefaultOptions.NogoodDecay >= 1 {
		t.Fatalf("invalid DefaultOptions.NogoodDecay: %v", DefaultOptions.NogoodDecay)
	}
	if !DefaultOptions.UseCPIP {
		t.Fatalf("expected DefaultOptions.UseCPIP to be true")
	}
	if DefaultOptions.DisableRestarts {
		t.Fatalf("expected DefaultOptions.DisableRestarts to be false")
	}
	if DefaultOptions.ConflictBeforeReduce == 0 || DefaultOptions.ConflictBeforeReduceInc == 0 || DefaultOptions.InitialRestartConflicts == 0 {
		t.Fatalf("expected positive budget defaults, got %+v", DefaultOptions)
	}

	// Omitted options return DefaultOptions.
	gotDefault := resolveOptions()
	if gotDefault.VariableDecay != DefaultOptions.VariableDecay ||
		gotDefault.NogoodDecay != DefaultOptions.NogoodDecay ||
		gotDefault.UseCPIP != DefaultOptions.UseCPIP ||
		gotDefault.PhaseSaving != DefaultOptions.PhaseSaving ||
		gotDefault.InitialRestartConflicts != DefaultOptions.InitialRestartConflicts ||
		gotDefault.RestartConflictsInc != DefaultOptions.RestartConflictsInc {
		t.Fatalf("resolveOptions() mismatch: got %+v, want %+v", gotDefault, DefaultOptions)
	}

	// Zero-valued struct fills invalid decays and zero budgets while preserving
	// explicit zero RestartConflictsInc and false booleans.
	gotZero := resolveOptions(Options{})
	if gotZero.VariableDecay != DefaultOptions.VariableDecay ||
		gotZero.NogoodDecay != DefaultOptions.NogoodDecay ||
		gotZero.ConflictBeforeReduce != DefaultOptions.ConflictBeforeReduce ||
		gotZero.ConflictBeforeReduceInc != DefaultOptions.ConflictBeforeReduceInc ||
		gotZero.InitialRestartConflicts != DefaultOptions.InitialRestartConflicts {
		t.Fatalf("resolveOptions(Options{}) did not fill defaults: %+v", gotZero)
	}
	if gotZero.RestartConflictsInc != 0 || gotZero.PhaseSaving || gotZero.UseCPIP || gotZero.DisableRestarts {
		t.Fatalf("resolveOptions(Options{}) overwrote explicit zero/false fields: %+v", gotZero)
	}
	if !resolveOptions(Options{DisableRestarts: true}).DisableRestarts {
		t.Fatalf("resolveOptions did not preserve DisableRestarts=true")
	}

	// Valid custom fields are preserved untouched.
	custom := Options{
		VariableDecay:           0.8,
		NogoodDecay:             0.99,
		MaxConflicts:            500,
		Timeout:                 2 * time.Second,
		PhaseSaving:             false,
		UseCPIP:                 false,
		ConflictBeforeReduce:    1000,
		ConflictBeforeReduceInc: 500,
		InitialRestartConflicts: 50,
		RestartConflictsInc:     250,
	}
	gotCustom := resolveOptions(custom)
	if gotCustom.VariableDecay != custom.VariableDecay ||
		gotCustom.NogoodDecay != custom.NogoodDecay ||
		gotCustom.MaxConflicts != custom.MaxConflicts ||
		gotCustom.Timeout != custom.Timeout ||
		gotCustom.PhaseSaving != custom.PhaseSaving ||
		gotCustom.UseCPIP != custom.UseCPIP ||
		gotCustom.ConflictBeforeReduce != custom.ConflictBeforeReduce ||
		gotCustom.ConflictBeforeReduceInc != custom.ConflictBeforeReduceInc ||
		gotCustom.InitialRestartConflicts != custom.InitialRestartConflicts ||
		gotCustom.RestartConflictsInc != custom.RestartConflictsInc {
		t.Fatalf("resolveOptions(custom) modified valid fields: got %+v, want %+v", gotCustom, custom)
	}
}
