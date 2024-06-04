package fzn

import (
	"fmt"
	"io"
	"slices"

	"github.com/rhartert/gofzn/fzn"
	"github.com/rhartert/yacs/yacs"
	"github.com/rhartert/yacs/yacs/core"
)

func ParseFZN(solver *yacs.Solver, reader io.Reader) error {
	return fzn.Parse(reader, &handler{
		solver:            solver,
		identifiers:       map[string]bool{},
		intSetVars:        map[string]core.VarIntSet{},
		intRangeVars:      map[string]core.VarIntRange{},
		boolVars:          map[string]core.VarBool{},
		intSetVarArrays:   map[string][]core.VarIntSet{},
		intRangeVarArrays: map[string][]core.VarIntRange{},
		boolVarArrays:     map[string][]core.VarBool{},
	})
}

type handler struct {
	solver *yacs.Solver

	identifiers map[string]bool

	intSetVars   map[string]core.VarIntSet
	intRangeVars map[string]core.VarIntRange
	boolVars     map[string]core.VarBool

	intSetVarArrays   map[string][]core.VarIntSet
	intRangeVarArrays map[string][]core.VarIntRange
	boolVarArrays     map[string][]core.VarBool

	intBuffer []int
}

func (h *handler) reserveIdentifier(id string) error {
	if h.identifiers[id] {
		return fmt.Errorf("identifier %q is already used", id)
	}
	h.identifiers[id] = true
	return nil
}

func (h *handler) HandlePredicate(p *fzn.Predicate) error {
	return nil // drop predicate
}

func (h *handler) HandleParamDeclaration(pd *fzn.ParamDeclaration) error {
	if err := h.reserveIdentifier(pd.Identifier); err != nil {
		return err
	}

	switch pd.Type {
	case fzn.ParTypeBool:
		return nil
	case fzn.ParTypeFloat:
		return nil
	case fzn.ParTypeInt:
		return nil
	case fzn.ParTypeSetOfInt:
		return nil
	default:
		return fmt.Errorf("parameter type %q is not supported", pd.Type)
	}
}

func (h *handler) HandleVarDeclaration(vd *fzn.VarDeclaration) error {
	if err := h.reserveIdentifier(vd.Identifier); err != nil {
		return err
	}

	switch vd.Variable.Type {
	case fzn.VarTypeBool:

		if vd.Array == nil {
			x := h.solver.VarBool()
			h.boolVars[vd.Identifier] = x
		}

		size := vd.Array.End - vd.Array.Start + 1
		array := make([]core.VarBool, size)
		for i := range array {
			array[i] = h.solver.VarBool()
		}
		h.boolVarArrays[vd.Identifier] = array
		return nil

	case fzn.VarTypeIntRange:

		min := core.MinInt
		max := core.MaxInt

		if d := vd.Variable.IntDomain; d != nil {
			if len(d.Values) != 1 {
				return fmt.Errorf("domain should be a single range")
			}
			if m := d.Values[0][0]; m < min {
				return fmt.Errorf("minimum int is %d, got %d", core.MinInt, m)
			} else {
				min = m
			}
			if m := d.Values[0][0]; m > max {
				return fmt.Errorf("maximum int is %d, got %d", core.MaxInt, m)
			} else {
				max = m
			}
		}

		if vd.Array == nil {
			x := h.solver.VarIntRange(min, max)
			h.intRangeVars[vd.Identifier] = x
			return nil
		}

		size := vd.Array.End - vd.Array.Start + 1
		array := make([]core.VarIntRange, size)
		for i := range array {
			array[i] = h.solver.VarIntRange(min, max)
		}
		h.intRangeVarArrays[vd.Identifier] = array
		return nil

	case fzn.VarTypeIntSet:

		if len(vd.Variable.IntDomain.Values) == 0 {
			return fmt.Errorf("set of int should have a domain")
		}

		h.intBuffer = h.intBuffer[:0] // reset
		for _, r := range vd.Variable.IntDomain.Values {
			if r[1] < r[0] {
				return fmt.Errorf("inconsistent domain")
			}
			for v := r[0]; v <= r[1]; v++ {
				h.intBuffer = append(h.intBuffer, v)
			}
		}

		slices.Sort(h.intBuffer)
		domain := slices.Compact(h.intBuffer)
		if len(domain) != len(h.intBuffer) {
			return fmt.Errorf("duplicate values in domain")
		}

		if vd.Array == nil {
			x := h.solver.VarIntSetFromValues(domain)
			h.intSetVars[vd.Identifier] = x
			return nil
		}

		size := vd.Array.End - vd.Array.Start + 1
		array := make([]core.VarIntSet, size)
		for i := range array {
			array[i] = h.solver.VarIntSetFromValues(domain)
		}
		h.intSetVarArrays[vd.Identifier] = array
		return nil

	default:
		return fmt.Errorf("variable type %q is not supported", vd.Variable.Type)
	}
}

func (h *handler) HandleSolveGoal(s *fzn.SolveGoal) error {
	switch s.SolveMethod {
	case fzn.SolveMethodSatisfy:
		return nil
	case fzn.SolveMethodMinimize:
		return nil
	case fzn.SolveMethodMaximize:
		return nil
	default:
		return fmt.Errorf("solve method %q is not supported", s.SolveMethod)
	}
}

func (h *handler) HandleConstraint(c *fzn.Constraint) error {
	switch c.Identifier {
	default:
		return fmt.Errorf("constraint %q is not supported", c.Identifier)
	}
}
