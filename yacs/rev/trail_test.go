package rev

import (
	"reflect"
	"testing"
)

type change func()

func (c change) Undo() {
	c()
}

func TestUndoState_noState(t *testing.T) {
	sc := NewStateController()
	sc.UndoState()
	sc.UndoState()
}

func TestUndoAll_noState(t *testing.T) {
	sc := NewStateController()
	sc.UndoAll()
	sc.UndoAll()
}

func TestTimestamp(t *testing.T) {
	sc := NewStateController()

	if got := sc.Timestamp(); got != 0 {
		t.Errorf("Timestamp() = %v, want %v", got, 0)
	}

	sc.NewState()
	if got := sc.Timestamp(); got != 1 {
		t.Errorf("Timestamp() = %v, want %v", got, 1)
	}
	sc.NewState()
	if got := sc.Timestamp(); got != 2 {
		t.Errorf("Timestamp() = %v, want %v", got, 2)
	}
	sc.UndoState()
	if got := sc.Timestamp(); got != 3 {
		t.Errorf("Timestamp() = %v, want %v", got, 3)
	}
	sc.NewState()
	if got := sc.Timestamp(); got != 4 {
		t.Errorf("Timestamp() = %v, want %v", got, 4)
	}
	sc.UndoAll()
	if got := sc.Timestamp(); got != 5 {
		t.Errorf("Timestamp() = %v, want %v", got, 5)
	}
}

func TestSave_noLevel(t *testing.T) {
	got := []string{} // populated by changes
	want := []string{}

	sc := NewStateController()
	sc.Save(change(func() {
		got = append(got, "A")
	}))
	sc.Save(change(func() {
		got = append(got, "B")
	}))

	sc.UndoState()
	if !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
}

func TestSave_undoOneLevel(t *testing.T) {
	got := []string{} // populated by changes
	want := []string{"B", "A"}

	sc := NewStateController()
	sc.NewState()
	sc.Save(change(func() {
		got = append(got, "A")
	}))
	sc.Save(change(func() {
		got = append(got, "B")
	}))

	sc.UndoState()
	if !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
}

func TestSave_multipleLevels(t *testing.T) {
	got := []string{} // populated by changes

	sc := NewStateController()
	sc.NewState()
	sc.NewState()
	sc.Save(change(func() {
		got = append(got, "A")
	}))
	sc.NewState()
	sc.Save(change(func() {
		got = append(got, "B")
	}))
	sc.Save(change(func() {
		got = append(got, "C")
	}))
	sc.NewState()
	sc.Save(change(func() {
		got = append(got, "D")
	}))
	sc.NewState()

	sc.UndoState()
	if want := []string{}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
	sc.UndoState()
	if want := []string{"D"}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
	sc.UndoState()
	if want := []string{"D", "C", "B"}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
	sc.UndoState()
	if want := []string{"D", "C", "B", "A"}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
	sc.UndoState()
	if want := []string{"D", "C", "B", "A"}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
	sc.UndoState()
	if want := []string{"D", "C", "B", "A"}; !reflect.DeepEqual(got, want) {
		t.Errorf("got: %v, want %v", got, want)
	}
}
