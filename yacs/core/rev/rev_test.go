package rev

import (
	"reflect"
	"testing"
)

type change func()

func (c change) Reverse() {
	c()
}

func TestUndoLevel_noState(t *testing.T) {
	tr := Trail{}
	tr.UndoLevel()
	tr.UndoLevel()
}

func TestUndoAll_noState(t *testing.T) {
	tr := Trail{}
	tr.UndoAll()
	tr.UndoAll()
}

func TestTimestamp(t *testing.T) {
	tr := Trail{}

	if got := tr.Timestamp(); got != 0 {
		t.Errorf("Timestamp() = %v, want %v", got, 0)
	}

	tr.NewLevel()
	if got := tr.Timestamp(); got != 1 {
		t.Errorf("Timestamp() = %v, want %v", got, 1)
	}
	tr.NewLevel()
	if got := tr.Timestamp(); got != 2 {
		t.Errorf("Timestamp() = %v, want %v", got, 2)
	}
	tr.UndoLevel()
	if got := tr.Timestamp(); got != 3 {
		t.Errorf("Timestamp() = %v, want %v", got, 3)
	}
	tr.NewLevel()
	if got := tr.Timestamp(); got != 4 {
		t.Errorf("Timestamp() = %v, want %v", got, 4)
	}
	tr.UndoAll()
	if got := tr.Timestamp(); got != 5 {
		t.Errorf("Timestamp() = %v, want %v", got, 5)
	}
}

func TestRecord_noLevel(t *testing.T) {
	got := []string{} // populated by changes
	want := []string{}

	tr := Trail{}
	tr.Record(change(func() {
		got = append(got, "A")
	}))
	tr.Record(change(func() {
		got = append(got, "B")
	}))

	tr.UndoLevel()
	if !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
}

func TestRecord_undoOneLevel(t *testing.T) {
	got := []string{} // populated by changes
	want := []string{"B", "A"}

	tr := Trail{}
	tr.NewLevel()
	tr.Record(change(func() {
		got = append(got, "A")
	}))
	tr.Record(change(func() {
		got = append(got, "B")
	}))

	tr.UndoLevel()
	if !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
}

func TestRecord_multipleLevels(t *testing.T) {
	got := []string{} // populated by changes

	tr := Trail{}
	tr.NewLevel()
	tr.NewLevel()
	tr.Record(change(func() {
		got = append(got, "A")
	}))
	tr.NewLevel()
	tr.Record(change(func() {
		got = append(got, "B")
	}))
	tr.Record(change(func() {
		got = append(got, "C")
	}))
	tr.NewLevel()
	tr.Record(change(func() {
		got = append(got, "D")
	}))
	tr.NewLevel()

	tr.UndoLevel()
	if want := []string{}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
	tr.UndoLevel()
	if want := []string{"D"}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
	tr.UndoLevel()
	if want := []string{"D", "C", "B"}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
	tr.UndoLevel()
	if want := []string{"D", "C", "B", "A"}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
	tr.UndoLevel()
	if want := []string{"D", "C", "B", "A"}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
	tr.UndoLevel()
	if want := []string{"D", "C", "B", "A"}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
}
