package core

import (
	"github.com/rhartert/queues"
	"github.com/rhartert/yacs/yacs/core/rev"
)

type Core struct {
	PropagQueue *queues.Queue[Constraint]
	Trail       *rev.Trail

	// Indicate that the problem cannot be solved.
	inConflictR rev.R[bool]

	Objective Objective

	constraints []Constraint
}

func NewState(trail *rev.Trail) *Core {
	return &Core{
		PropagQueue: queues.NewWithCapa[Constraint](16),
		Trail:       trail,
		inConflictR: rev.NewR(trail, false),
	}
}

func (core *Core) AddConstraint(c Constraint) bool {
	core.constraints = append(core.constraints, c)
	ok := c.Init()
	if !ok {
		core.inConflictR.Set(true)
	}
	return ok
}

func (c *Core) NewLevel() {
	c.Trail.NewLevel()
}

func (c *Core) UndoLevel() {
	c.Trail.UndoLevel()
}

func (c *Core) UndoAll() {
	c.Trail.UndoAll()
}

func (core *Core) Enqueue(c Constraint) {
	if !c.IsEnqueued() {
		core.PropagQueue.Enqueue(c)
		c.MarkEnqueued()
	}
}

func (core *Core) Propagate() bool {
	if core.inConflictR.Value() {
		return false
	}

	ok := core.Objective.Propagate()
	for !core.PropagQueue.IsEmpty() && ok {
		c := core.PropagQueue.Dequeue()

		// Allow the constraint to re-enqueue itself if it is idempotent.
		if !c.IsIdempotent() {
			c.MarkDequeued()
		}

		ok = c.Propagate()
		c.MarkDequeued()
	}

	// Empty the queue. This only does something if a conflict was found.
	for !core.PropagQueue.IsEmpty() {
		c := core.PropagQueue.Dequeue()
		c.MarkDequeued()
	}

	core.inConflictR.Set(!ok)
	return ok
}

func (core *Core) TightenObjective() {
	core.Objective.Tighten()
}

type Objective struct {
	Obj      VarIntRange
	Minimize bool
	Best     int
}

func (o *Objective) Tighten() {
	if o.Obj == nil {
		return
	}
	if o.Minimize {
		o.Best = o.Obj.Max() - 1
	} else {
		o.Best = o.Obj.Min() + 1
	}
}

func (o *Objective) Propagate() bool {
	if o.Obj == nil {
		return true
	}
	if o.Minimize {
		return o.Obj.UpdateMax(o.Best)
	} else {
		return o.Obj.UpdateMin(o.Best)
	}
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
