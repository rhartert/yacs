package core

import (
	"fmt"
	"slices"
	"strings"

	"github.com/rhartert/yacs/yacs/core/rev"
)

type IntVar interface {
	IsAssigned() bool
	Min() int
	Max() int
	Size() int
	UpdateMin(v int) bool
	UpdateMax(v int) bool
	Assign(v int) bool
	Remove(v int) bool
	Contains(v int) bool
	WatchAssign(c Constraint)
	WatchBounds(c Constraint)
	WatchChange(c Constraint)
}

type intVarSet struct {
	core           *Core
	values         []int
	positions      []int
	sizeR          rev.R[int]
	initMin        int
	initMax        int
	minR           rev.R[int]
	maxR           rev.R[int]
	watchersAssign []Constraint
	watchersBounds []Constraint
	watchersChange []Constraint
}

func NewIntVar(core *Core, min int, max int) IntVar {
	x := &intVarSet{
		core:           core,
		values:         make([]int, max-min+1),
		positions:      make([]int, max-min+1),
		sizeR:          rev.NewR(core.Trail, max-min+1),
		initMin:        min,
		initMax:        max,
		minR:           rev.NewR(core.Trail, min),
		maxR:           rev.NewR(core.Trail, max),
		watchersAssign: make([]Constraint, 0, 8),
		watchersBounds: make([]Constraint, 0, 8),
		watchersChange: make([]Constraint, 0, 8),
	}

	for i := range len(x.values) {
		x.values[i] = i + x.initMin
		x.positions[i] = i
	}

	return x
}

func (x *intVarSet) Size() int {
	return x.sizeR.Value()
}

func (x *intVarSet) IsAssigned() bool {
	return x.sizeR.Value() == 1
}

func (x *intVarSet) Contains(v int) bool {
	if v < x.initMin || x.initMax < v {
		return false
	}
	return x.positions[v-x.initMin] < x.sizeR.Value()
}

func (x *intVarSet) Min() int {
	return x.minR.Value()
}

func (x *intVarSet) Max() int {
	return x.maxR.Value()
}

func (x *intVarSet) Assign(v int) bool {
	if v < x.initMin || x.initMax < v {
		return false
	}

	size := x.sizeR.Value()
	if size == 1 {
		return true
	}

	p := x.positions[v-x.initMin]
	if p >= size {
		return false
	}

	x.swap(0, p)
	x.sizeR.Set(1)
	x.minR.Set(v)
	x.maxR.Set(v)

	x.enqueueAssign()
	x.enqueueBounds()
	x.enqueueChange()

	return true
}

func (x *intVarSet) Remove(v int) bool {
	min := x.minR.Value()
	max := x.maxR.Value()

	if v < min || max < v { // never was in the domain
		return true
	}

	size := x.sizeR.Value()
	p := x.positions[v-x.initMin]
	if p >= size { // already removed
		return true
	}

	if size == 1 {
		return false
	}

	size--
	x.swap(p, size)
	x.sizeR.Set(size)

	if size == 1 {
		if v == min {
			x.minR.Set(max)
		} else {
			x.maxR.Set(min)
		}
		x.enqueueAssign()
		x.enqueueBounds()
		x.enqueueChange()
		return true
	}

	switch v {
	case min:
		i := min - x.initMin + 1
		for x.positions[i] >= size {
			i++
		}
		x.minR.Set(i + x.initMin)
		x.enqueueBounds()
	case max:
		i := max - x.initMin - 1
		for x.positions[i] >= size {
			i--
		}
		x.maxR.Set(i + x.initMin)
		x.enqueueBounds()
	}

	x.enqueueChange()
	return true
}

func (x *intVarSet) WatchAssign(c Constraint) {
	x.watchersAssign = append(x.watchersAssign, c)
}

func (x *intVarSet) WatchBounds(c Constraint) {
	x.watchersBounds = append(x.watchersBounds, c)
}

func (x *intVarSet) WatchChange(c Constraint) {
	x.watchersChange = append(x.watchersChange, c)
}

func (x *intVarSet) UpdateMin(v int) bool {
	min := x.minR.Value()
	if v <= min {
		return true
	}

	max := x.maxR.Value()
	if v > max {
		return false
	}

	if v == max {
		x.swap(0, x.positions[v-x.initMin])
		x.sizeR.Set(1)
		x.minR.Set(v)
		x.enqueueAssign()
		x.enqueueBounds()
		x.enqueueChange()
	}

	size := x.sizeR.Value()
	i := min - x.initMin

	// Remove values.
	for i < v-x.initMin {
		p := x.positions[i]
		if p < size {
			size--
			x.swap(p, size)
		}
		i++
	}

	// Find new min.
	for size <= x.positions[i] {
		i++
	}

	x.sizeR.Set(size)
	x.minR.Set(i + x.initMin)

	if size == 1 {
		x.enqueueAssign()
	}
	x.enqueueBounds()
	x.enqueueChange()
	return true
}

func (x *intVarSet) UpdateMax(v int) bool {
	max := x.maxR.Value()
	if max <= v {
		return true
	}

	min := x.minR.Value()
	if v < min {
		return false
	}

	if v == min {
		x.swap(0, x.positions[v-x.initMin])
		x.sizeR.Set(1)
		x.maxR.Set(v)
		x.enqueueAssign()
		x.enqueueBounds()
		x.enqueueChange()
	}

	size := x.sizeR.Value()
	i := max - x.initMin

	// Remove values.
	for i < v-x.initMin {
		p := x.positions[i]
		if p < size {
			size--
			x.swap(p, size)
		}
		i--
	}

	// Find new max.
	for size <= x.positions[i] {
		i--
	}

	x.sizeR.Set(size)
	x.maxR.Set(i + x.initMin)

	if size == 1 {
		x.enqueueAssign()
	}
	x.enqueueBounds()
	x.enqueueChange()
	return true
}

func (x *intVarSet) String() string {
	size := x.sizeR.Value()
	if size == 1 {
		return fmt.Sprintf("{%d}", x.values[0])
	}

	sorted := slices.Clone(x.values[:size])
	slices.Sort(sorted)

	sb := strings.Builder{}
	sb.WriteString(fmt.Sprintf("{%d", sorted[0]))
	for _, v := range sorted[1:] {
		sb.WriteString(fmt.Sprintf(", %d", v))
	}
	sb.WriteByte('}')
	return sb.String()
}

func (x *intVarSet) swap(p1, p2 int) {
	v1 := x.values[p1]
	v2 := x.values[p2]
	x.values[p1] = v2
	x.values[p2] = v1
	x.positions[v1-x.initMin] = p2
	x.positions[v2-x.initMin] = p1
}

func (x *intVarSet) enqueueAssign() {
	for _, w := range x.watchersAssign {
		x.core.Enqueue(w)
	}
}

func (x *intVarSet) enqueueBounds() {
	for _, w := range x.watchersBounds {
		x.core.Enqueue(w)
	}
}

func (x *intVarSet) enqueueChange() {
	for _, w := range x.watchersChange {
		x.core.Enqueue(w)
	}
}
