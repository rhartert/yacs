package variables

// import (
// 	"github.com/rhartert/yacs/yacs/core"
// 	"github.com/rhartert/yacs/yacs/rev"
// 	"github.com/rhartert/yass/sat"
// )

// type intVar struct {
// 	core *core.Core

// 	// List of constraint that must be propagated once a change to the domain
// 	// of this variable happens.
// 	watchers []core.Constraint

// 	initMin  int
// 	initMax  int
// 	minIndex rev.Rev[int]
// 	maxIndex rev.Rev[int]

// 	// Literal i represents [i+initMin <= intVar].
// 	//
// 	// Example:
// 	//
// 	// Dom(X) = [2..4]
// 	// 0<=X  1<=X  2<=X  3<=X  4<=X  5<=X  6<=X
// 	// TRUE  TRUE  TRUE  ?     ?     FALSE FALSE
// 	literals []sat.Literal
// }

// func NewIntVar(core *core.Core, initMin int, initMax int) (core.IntVar, bool) {
// 	if initMin > initMax {
// 		return nil, false
// 	}

// 	iv := &intVar{
// 		initMin:  initMin,
// 		initMax:  initMax,
// 		minIndex: rev.New(core.Trail, 0),
// 		maxIndex: rev.New(core.Trail, initMax-initMin),
// 		literals: make([]sat.Literal, initMax-initMin+1),
// 	}

// 	// Add literals [i+initMin <= X]
// 	for i := range iv.literals {
// 		lit := iv.core.SATCore.AddVariable()
// 		iv.literals[i] = sat.PositiveLiteral(lit)
// 	}

// 	// Add clauses [v <= X] => [v-1 <= X].
// 	for i := 1; i < len(iv.literals); i++ {
// 		iv.core.SATCore.AddClause([]sat.Literal{
// 			iv.literals[i].Opposite(),
// 			iv.literals[i-1],
// 		})
// 	}

// 	return iv, true
// }

// // LitMinGE returns a literal that is true if v <= x or false otherwise.
// func (x *intVar) LitMinGE(v int) sat.Literal {
// 	if v <= x.initMin {
// 		return x.core.LitTrue()
// 	}
// 	return x.literals[v-x.initMin]
// }

// // LitMaxLE returns a literal that is true if x <= v or false otherwise.
// func (x *intVar) LitMaxLE(v int) sat.Literal {
// 	if v >= x.initMax {
// 		return x.core.LitTrue()
// 	}
// 	return x.literals[v-x.initMin+1].Opposite()
// }

// func (x *intVar) Min() int {
// 	i := x.minIndex.Value() + 1
// 	for i < len(x.literals) && x.core.SATCore.LitValue(x.literals[i]) == sat.True {
// 		i++
// 	}
// 	i--
// 	x.minIndex.Set(i)
// 	return x.initMin + i
// }

// func (x *intVar) Max() int {
// 	i := x.maxIndex.Value()
// 	for x.core.SATCore.LitValue(x.literals[i]) == sat.False {
// 		i--
// 	}
// 	x.maxIndex.Set(i)
// 	return x.initMin + i
// }

// func (x *intVar) Size() int {
// 	return x.Max() - x.Min() + 1
// }

// func (x *intVar) IsAssigned() bool {
// 	return x.Min() == x.Max()
// }

// func (x *intVar) UpdateMin(v int, reason []sat.Literal) bool {
// 	expl := make([]sat.Literal, len(reason)+1)
// 	copy(expl[1:], reason)
// 	expl[0] = x.LitMinGE(v)

// 	x.core.Enqueue(x.watchers)

// 	x.core.SATCore.AddClause(expl)
// 	return true
// }

// func (x *intVar) UpdateMax(v int, reason []sat.Literal) bool {
// 	expl := make([]sat.Literal, len(reason)+1)
// 	copy(expl[1:], reason)
// 	expl[0] = x.LitMaxLE(v)

// 	x.core.Enqueue(x.watchers)

// 	x.core.SATCore.AddClause(expl)
// 	return true
// }

// func (x *intVar) Assign(v int, reason []sat.Literal) bool {
// 	return x.UpdateMin(v, reason) && x.UpdateMax(v, reason)
// }

// func (x *intVar) Watch(c core.Constraint) {
// 	x.watchers = append(x.watchers, c)
// }
