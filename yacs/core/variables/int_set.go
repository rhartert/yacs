package variables

import (
	"fmt"
	"slices"
	"strings"

	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/core/rev"
)

type intVarSet struct {
	core           *core.Core
	values         []int
	positions      []int
	sizeR          rev.R[int]
	initMin        int
	initMax        int
	minR           rev.R[int]
	maxR           rev.R[int]
	watchersAssign []core.Constraint
	watchersBounds []core.Constraint
	watchersChange []core.Constraint
}

func NewIntVarSet(c *core.Core, min int, max int) core.VarIntSet {
	x := &intVarSet{
		core:           c,
		values:         make([]int, max-min+1),
		positions:      make([]int, max-min+1),
		sizeR:          rev.NewR(c.Trail, max-min+1),
		initMin:        min,
		initMax:        max,
		minR:           rev.NewR(c.Trail, min),
		maxR:           rev.NewR(c.Trail, max),
		watchersAssign: make([]core.Constraint, 0, 8),
		watchersBounds: make([]core.Constraint, 0, 8),
		watchersChange: make([]core.Constraint, 0, 8),
	}

	for i := range len(x.values) {
		x.values[i] = i + x.initMin
		x.positions[i] = i
	}

	return x
}

func NewIntVarSetFromValues(c *core.Core, domain []int) core.VarIntSet {
	min := slices.Min(domain)
	max := slices.Max(domain)

	values := make([]int, max-min+1)
	positions := make([]int, max-min+1)

	for i := range values {
		values[i] = i + min
		positions[i] = i
	}

	size := 0
	for _, v1 := range domain {
		i1 := v1 - min
		p1 := positions[i1]
		v2 := values[size] // p2 = size
		i2 := v2 - min
		positions[i1] = size
		positions[i2] = p1
		values[size] = v1
		values[p1] = v2
		size++
	}

	return &intVarSet{
		core:           c,
		values:         values,
		positions:      positions,
		sizeR:          rev.NewR(c.Trail, size),
		initMin:        min,
		initMax:        max,
		minR:           rev.NewR(c.Trail, min),
		maxR:           rev.NewR(c.Trail, max),
		watchersAssign: make([]core.Constraint, 0, 8),
		watchersBounds: make([]core.Constraint, 0, 8),
		watchersChange: make([]core.Constraint, 0, 8),
	}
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

func (x *intVarSet) Delta(oldSize int, outDelta *[]int) {
	size := x.sizeR.Value()
	if oldSize <= size {
		return
	}
	delta := (*outDelta)[:0]
	for _, v := range x.values[size:oldSize] {
		delta = append(delta, v)
	}
	*outDelta = delta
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

func (x *intVarSet) WatchAssign(c core.Constraint) {
	x.watchersAssign = append(x.watchersAssign, c)
}

func (x *intVarSet) WatchBounds(c core.Constraint) {
	x.watchersBounds = append(x.watchersBounds, c)
}

func (x *intVarSet) WatchRemove(c core.Constraint) {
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
