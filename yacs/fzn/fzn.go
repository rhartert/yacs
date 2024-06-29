package fzn

import (
	"fmt"
	"io"

	"github.com/rhartert/gofzn/fzn"
	"github.com/rhartert/yacs/yacs"
)

func ParseFZN(solver *yacs.Solver, reader io.Reader) error {
	return fzn.Parse(reader, &handler{
		solver: solver,
	})
}

type Variable struct {
	varType      fzn.Variable
	isDefined    bool
	isIntroduced bool
	definedBy    *Constraint
	annotations  []fzn.Annotation
}

type array struct {
	identifiers []string
	isVariable  bool
	isParam     bool
}

type handler struct {
	solver      *yacs.Solver         // the solver
	arrays      map[string]array     // set of arrays
	constraints []Constraint         // constraints
	variables   map[string]*Variable // variables
}

func (h *handler) HandlePredicate(p *fzn.Predicate) error {
	return nil // drop predicate
}

func (h *handler) HandleParamDeclaration(pd *fzn.ParamDeclaration) error {
	return fmt.Errorf("not implemented")
}

func (h *handler) HandleVarDeclaration(vd *fzn.VarDeclaration) error {
	if vd.Array == nil {
		return h.parseSingleVar(vd)
	} else {
		return h.parseVarArray(vd)
	}
}

func (h *handler) HandleConstraint(c *fzn.Constraint) error {
	constraint, err := h.parseConstraint(c)
	if err != nil {
		return err
	}
	h.constraints = append(h.constraints, *constraint)
	return nil
}

func (h *handler) HandleSolveGoal(s *fzn.SolveGoal) error {
	switch s.SolveMethod {
	case fzn.SolveMethodSatisfy:
		return nil
	default:
		return fmt.Errorf("solve method %q is not supported", s.SolveMethod)
	}
}
