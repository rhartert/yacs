// Package rev contains the implementation of a trail and a generic reversible
// type R.
package rev

// Change is the interface that represents a reversible state change.
type Change interface {
	Reverse()
}

type Trail struct {
	changes   []Change
	states    []int
	timestamp int64
}

// Timestamp returns the current timestamp.
func (tr *Trail) Timestamp() int64 {
	return tr.timestamp
}

// Save saves the change applied to the current state.
func (tr *Trail) Record(c Change) {
	tr.changes = append(tr.changes, c)
}

// NewNode marks the beginning of a new node.
func (tr *Trail) NewLevel() {
	tr.timestamp++
	tr.states = append(tr.states, len(tr.changes))
}

// UndoState undoes the current state by undoing all the changes applied since
// the last NewState call. Changes are undone in a LIFO manner, undoing the
// most recent change first and so on.
func (tr *Trail) UndoLevel() {
	tr.timestamp++
	if len(tr.states) > 0 {
		s := tr.states[len(tr.states)-1]
		tr.states = tr.states[:len(tr.states)-1]
		tr.undoUntil(s)
	}
}

// UndoAll undoes all the states and changes.
func (tr *Trail) UndoAll() {
	tr.undoUntil(0)
	tr.states = tr.states[:0]
	tr.timestamp++
}

func (tr *Trail) undoUntil(size int) {
	for len(tr.changes) > size {
		tr.changes[len(tr.changes)-1].Reverse()
		tr.changes = tr.changes[:len(tr.changes)-1]
	}
}

type R[T comparable] struct {
	trail   *Trail
	current T
	olds    []T
}

func NewR[T comparable](trail *Trail, init T) R[T] {
	return R[T]{
		trail:   trail,
		current: init,
		olds:    []T{},
	}
}

func (r *R[T]) Value() T {
	return r.current
}

func (r *R[T]) Set(v T) {
	if v != r.current {
		r.olds = append(r.olds, r.current)
		r.current = v
		r.trail.Record((*rChange[T])(r))
	}
}

// rChange wraps reversible R to privately implement the Change interface.
type rChange[T comparable] R[T]

func (r *rChange[T]) Reverse() {
	r.current = r.olds[len(r.olds)-1]
	r.olds = r.olds[:len(r.olds)-1]
}
