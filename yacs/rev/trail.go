// Package trail ...
package rev

// Change is the interface that represent an undoable state change.
type Change interface {
	Undo()
}

// Controller ...
type Trail interface {
	Timestamp() int64
	Save(c Change)
	NewState()
	UndoState()
	UndoAll()
}

// controller is the actual implementation of the Controller interface.
type controller struct {
	changes   []Change
	states    []int
	timestamp int64
}

// NewStateController returns a new StateController ready to be used.
func NewStateController() Trail {
	return &controller{
		changes:   []Change{},
		states:    []int{},
		timestamp: 0,
	}
}

// Timestamp returns the current timestamp.
func (sc *controller) Timestamp() int64 {
	return sc.timestamp
}

// Save saves the change applied to the current state.
func (sc *controller) Save(c Change) {
	sc.changes = append(sc.changes, c)
}

// NewNode marks the beginning of a new node.
func (sc *controller) NewState() {
	sc.timestamp++
	sc.states = append(sc.states, len(sc.changes))
}

// UndoState undoes the current state by undoing all the changes applied since
// the last NewState call. Changes are undone in a LIFO manner, undoing the
// most recent change first and so on.
func (sc *controller) UndoState() {
	sc.timestamp++
	if len(sc.states) > 0 {
		s := sc.states[len(sc.states)-1]
		sc.states = sc.states[:len(sc.states)-1]
		sc.undoUntil(s)
	}
}

// UndoAll undoes all the states and changes.
func (sc *controller) UndoAll() {
	sc.undoUntil(0)
	sc.states = sc.states[:0]
	sc.timestamp++
}

func (sc *controller) undoUntil(size int) {
	for len(sc.changes) > size {
		sc.changes[len(sc.changes)-1].Undo()
		sc.changes = sc.changes[:len(sc.changes)-1]
	}
}
