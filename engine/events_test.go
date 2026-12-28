package engine

import "testing"

func TestStatusAndEventKindStrings(t *testing.T) {
	if Unknown.String() != "unknown" || Satisfiable.String() != "satisfiable" || Unsatisfiable.String() != "unsatisfiable" {
		t.Fatalf("unexpected Status.String() values")
	}
	if Status(99).String() != "unknown" {
		t.Fatalf("unexpected fallback Status.String()")
	}

	eventCases := []struct {
		kind EventKind
		want string
	}{
		{EventStart, "start"},
		{EventProgress, "progress"},
		{EventSolution, "solution"},
		{EventRestart, "restart"},
		{EventReduceDB, "reduce_db"},
		{EventFinish, "finish"},
		{EventKind(99), "unknown"},
	}
	for _, tc := range eventCases {
		if got := tc.kind.String(); got != tc.want {
			t.Errorf("EventKind(%d).String() = %q, want %q", tc.kind, got, tc.want)
		}
	}

	if DefaultOptions.VariableDecay <= 0 || DefaultOptions.VariableDecay >= 1 {
		t.Fatalf("invalid DefaultOptions.VariableDecay: %v", DefaultOptions.VariableDecay)
	}
	if DefaultOptions.NogoodDecay <= 0 || DefaultOptions.NogoodDecay >= 1 {
		t.Fatalf("invalid DefaultOptions.NogoodDecay: %v", DefaultOptions.NogoodDecay)
	}
	if !DefaultOptions.UseCPIP {
		t.Fatalf("expected DefaultOptions.UseCPIP to be true")
	}
}
