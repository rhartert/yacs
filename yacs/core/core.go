package core

import (
	"github.com/rhartert/queues"
	"github.com/rhartert/yacs/yacs/rev"
)

type Core struct {
	PropagQueue queues.Queue[Constraint]
	Trail       rev.Trail

	// Indicate that the problem cannot be solved.
	isFeasable bool

	// Propagation queue for constraints.
	propagQueue queues.Queue[Constraint]

	Objective Objective

	variables   []IntVar
	constraints []Constraint
}

func (core *Core) AddConstraint(c Constraint) bool {
	core.constraints = append(core.constraints, c)
	return c.Init()
}

func (c *Core) NewLevel() {
	c.Trail.NewState()
}

func (c *Core) UndoLevel() {
	c.Trail.UndoState()
}

func (core *Core) Enqueue(c Constraint) {
	if !c.IsEnqueued() {
		core.propagQueue.Enqueue(c)
		c.MarkEnqueued()
	}
}

func (core *Core) Propagate() bool {
	if !core.isFeasable {
		return false
	}

	conflict := false
	for !core.propagQueue.IsEmpty() && !conflict {
		c := core.propagQueue.Dequeue()

		// Allow the constraint to re-enqueue itself if it is idempotent.
		if !c.IsIdempotent() {
			c.MarkDequeued()
		}

		conflict = c.Propagate()
		c.MarkDequeued()
	}

	// Empty the queue. This only does something if a conflict was found.
	for !core.propagQueue.IsEmpty() {
		c := core.propagQueue.Dequeue()
		c.MarkDequeued()
	}

	return conflict
}

type Objective struct {
}

type DFSSearch struct {
}

type ConflictAnalyzer struct {
}

type Constraint interface {
	Propagate() bool
	Init() bool

	// IsIdempotent indicate the constraint is idempotent and should not enqueue
	// itself when changing the value of its variables.
	IsIdempotent() bool

	MarkEnqueued()
	MarkDequeued()
	IsEnqueued() bool
}
