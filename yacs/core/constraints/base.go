package constraints

type baseConstraint struct {
	idempotent bool
	enqueued   bool
}

func (bc *baseConstraint) IsIdempotent() bool {
	return bc.idempotent
}

func (bc *baseConstraint) MarkEnqueued() {
	bc.enqueued = true
}

func (bc *baseConstraint) MarkDequeued() {
	bc.enqueued = false
}

func (bc *baseConstraint) IsEnqueued() bool {
	return bc.enqueued
}
