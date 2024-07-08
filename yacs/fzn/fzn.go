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

type param struct {
	ID      string
	Literal fzn.Literal
}

type array struct {
	ids []int
}

type handler struct {
	claimed map[string]int
	next    int

	solver      *yacs.Solver      // the solver
	arrays      map[int]array     // set of arrays
	constraints []Constraint      // constraints
	params      map[int]param     // parameters
	variables   map[int]*Variable // variables
}

func (h *handler) nextID() int {
	id := h.next
	h.next++
	return id
}

func (h *handler) claimID(identifier string) (int, error) {
	if _, ok := h.claimed[identifier]; ok {
		return 0, fmt.Errorf("identifier already used: %q", identifier)
	}
	id := h.nextID()
	h.claimed[identifier] = id
	return id, nil
}

func (h *handler) getID(identifier string) (int, error) {
	if id, ok := h.claimed[identifier]; ok {
		return id, nil
	}
	return 0, fmt.Errorf("unknown identifier: %q", identifier)
}

func (h *handler) HandlePredicate(p *fzn.Predicate) error {
	return nil // drop predicate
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
