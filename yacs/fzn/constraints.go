package fzn

import (
	"fmt"

	"github.com/rhartert/gofzn/fzn"
)

type Constraint struct {
	Type    interface{}
	Anns    []fzn.Annotation
	Defines string
}

func (h *handler) parseConstraint(c *fzn.Constraint) (*Constraint, error) {
	ct, err := h.parseConstraintType(c)
	if err != nil {
		return nil, err
	}
	d, err := annToDefinedVar(c.Annotations)
	if err != nil {
		return nil, err
	}

	constraint := &Constraint{Type: ct, Anns: c.Annotations, Defines: d}

	if d != "" {
		id, err := h.getID(d)
		if err != nil {
			return nil, err
		}

		x, ok := h.variables[id]
		if !ok {
			return nil, fmt.Errorf("unknown variable %s", d)
		}
		x.definedBy = constraint
	}

	return constraint, nil
}

func (h *handler) parseConstraintType(c *fzn.Constraint) (interface{}, error) {
	switch c.Identifier {
	case "fzn_all_different_int":
		return h.parseFZNAllDiffInt(c)
	case "int_lin_eq":
		return h.parseIntLinEq(c)
	default:
		return nil, fmt.Errorf("unsupported constraint %q", c.Identifier)
	}
}

type IntLinEq struct {
	Coeffs []int
	Vars   []string
	Total  int
}

func (h *handler) parseIntLinEq(c *fzn.Constraint) (interface{}, error) {
	if len(c.Expressions) != 3 {
		return nil, fmt.Errorf("should have 3 expressions")
	}

	coeffs, err := exprTosliceInt(c.Expressions[0])
	if err != nil {
		return nil, fmt.Errorf("incorrect coeffs: %w", err)
	}
	vars, err := exprTosliceIdentifers(c.Expressions[1])
	if err != nil {
		return nil, fmt.Errorf("incorrect vars: %w", err)
	}
	total, err := exprToInt(c.Expressions[2])
	if err != nil {
		return nil, fmt.Errorf("incorrect rhs: %w", err)
	}

	if len(coeffs) != len(vars) {
		return nil, fmt.Errorf("different number of coeffs and vars")
	}

	return &IntLinEq{
		Coeffs: coeffs,
		Vars:   vars,
		Total:  total,
	}, nil
}

type FZNAllDiffInt struct {
	Vars []string
}

func (h *handler) parseFZNAllDiffInt(c *fzn.Constraint) (interface{}, error) {
	if len(c.Expressions) != 1 {
		return nil, fmt.Errorf("should have 1 expression")
	}

	vars, err := exprTosliceIdentifers(c.Expressions[0])
	if err != nil {
		return nil, fmt.Errorf("incorrect vars: %w", err)
	}

	return &FZNAllDiffInt{Vars: vars}, nil
}
