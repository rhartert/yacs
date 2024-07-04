package core

const (
	MinInt int = -1e9
	MaxInt int = 1e9
)

type VarBool interface {
	IsTrue() bool
	IsFalse() bool
	AssignTrue() bool
	AssignFalse() bool

	VarIntSet
}

type VarIntSet interface {
	Remove(v int) bool
	WatchRemove(c Constraint)
	Delta(oldSize int, outDelta *[]int)

	VarIntRange
}

type VarIntRange interface {
	Min() int
	Max() int
	Size() int
	UpdateMin(v int) bool
	UpdateMax(v int) bool
	Assign(v int) bool
	Contains(v int) bool
	WatchBounds(c Constraint)

	Var
}

type Var interface {
	IsAssigned() bool
	WatchAssign(c Constraint)
}
