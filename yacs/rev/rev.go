package rev

type Rev[T comparable] struct {
	sc           Trail
	currentValue T
	oldValues    []T
}

func New[T comparable](sc Trail, init T) *Rev[T] {
	return &Rev[T]{
		sc:           sc,
		currentValue: init,
		oldValues:    []T{},
	}
}

func (r *Rev[T]) Value() T {
	return r.currentValue
}

func (r *Rev[T]) Undo() {
	r.currentValue = r.oldValues[len(r.oldValues)-1]
	r.oldValues = r.oldValues[:len(r.oldValues)-1]
}

func (r *Rev[T]) Set(v T) {
	if v != r.currentValue {
		r.oldValues = append(r.oldValues, r.currentValue)
		r.currentValue = v
		r.sc.Save(r)
	}
}
