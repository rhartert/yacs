package variables

import (
	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/core/rev"
)

type boolDomain int8

const (
	boolDomainUnassigned boolDomain = 0b11
	boolDomainTrue       boolDomain = 0b10
	boolDomainFalse      boolDomain = 0b01
)

type boolVar struct {
	core     *core.Core
	domain   rev.R[boolDomain]
	watchers []core.Constraint
}

func NewBoolVar(c *core.Core) core.VarBool {
	return &boolVar{
		core:     c,
		domain:   rev.NewR(c.Trail, boolDomainUnassigned),
		watchers: make([]core.Constraint, 0, 8),
	}
}

func (x *boolVar) Size() int {
	switch x.domain.Value() {
	case boolDomainUnassigned:
		return 2
	default:
		return 1
	}
}

func (x *boolVar) IsAssigned() bool {
	return x.domain.Value() != boolDomainUnassigned
}

func (x *boolVar) IsTrue() bool {
	return x.domain.Value() == boolDomainTrue
}

func (x *boolVar) IsFalse() bool {
	return x.domain.Value() == boolDomainFalse
}

func (x *boolVar) Contains(v int) bool {
	if v < 0 || 1 < v {
		return false
	}
	d := x.domain.Value()
	return d&1<<v != 0
}

func (x *boolVar) Min() int {
	switch x.domain.Value() {
	case boolDomainTrue:
		return 1
	default:
		return 0
	}
}

func (x *boolVar) Max() int {
	switch x.domain.Value() {
	case boolDomainFalse:
		return 0
	default:
		return 1
	}
}

func (x *boolVar) Delta(oldSize int, outDelta *[]int) {
	if oldSize <= 1 {
		return
	}
	(*outDelta) = (*outDelta)[:0]
	switch x.domain.Value() {
	case boolDomainFalse:
		(*outDelta) = append((*outDelta), 0)
	case boolDomainTrue:
		(*outDelta) = append((*outDelta), 1)
	}
}

func (x *boolVar) Assign(v int) bool {
	if v < 0 || 1 < v {
		return false
	}
	switch x.domain.Value() {
	case boolDomainFalse:
		return v == 0
	case boolDomainTrue:
		return v == 1
	default: // unassigned
		if v == 1 {
			x.domain.Set(boolDomainTrue)
		} else {
			x.domain.Set(boolDomainFalse)
		}
		x.enqueueWatchers()
		return true
	}
}

func (x *boolVar) AssignTrue() bool {
	return x.Assign(1)
}

func (x *boolVar) AssignFalse() bool {
	return x.Assign(0)
}

func (x *boolVar) Remove(v int) bool {
	if v < 0 || 1 < v {
		return true
	}
	switch x.domain.Value() {
	case boolDomainFalse:
		return v != 0
	case boolDomainTrue:
		return v != 1
	default: // unassigned
		if v == 1 {
			x.domain.Set(boolDomainFalse)
		} else {
			x.domain.Set(boolDomainTrue)
		}
		x.enqueueWatchers()
		return true
	}
}

func (x *boolVar) WatchAssign(c core.Constraint) {
	x.watchers = append(x.watchers, c)
}

func (x *boolVar) WatchBounds(c core.Constraint) {
	x.watchers = append(x.watchers, c)
}

func (x *boolVar) WatchRemove(c core.Constraint) {
	x.watchers = append(x.watchers, c)
}

func (x *boolVar) UpdateMin(v int) bool {
	switch {
	case v < 0:
		return true
	case 1 < v:
		return false
	default:
		return x.Assign(v)
	}
}

func (x *boolVar) UpdateMax(v int) bool {
	switch {
	case v < 0:
		return false
	case 1 < v:
		return true
	default:
		return x.Assign(v)
	}
}

func (x *boolVar) String() string {
	switch x.domain.Value() {
	case boolDomainFalse:
		return "{0}"
	case boolDomainTrue:
		return "{1}"
	default: // unassigned
		return "{0, 1}"
	}
}

func (x *boolVar) enqueueWatchers() {
	for _, w := range x.watchers {
		x.core.Enqueue(w)
	}
}
