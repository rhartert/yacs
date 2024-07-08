package fzn

import (
	"fmt"

	"github.com/rhartert/gofzn/fzn"
)

func (h *handler) HandleVarDeclaration(vd *fzn.VarDeclaration) error {
	if vd.Array == nil {
		return h.parseSingleVar(vd)
	} else {
		return h.parseVarArray(vd)
	}
}

func (h *handler) parseSingleVar(vd *fzn.VarDeclaration) error {
	id, err := h.claimID(vd.Identifier)
	if err != nil {
		return err
	}

	isDefined := false
	isIntroduced := false
	for _, ann := range vd.Annotations {
		switch ann.Identifier {
		case "is_defined_var":
			isDefined = true
		case "var_is_introduced":
			isIntroduced = true
		}
	}

	h.variables[id] = &Variable{
		isDefined:    isDefined,
		isIntroduced: isIntroduced,
		varType:      vd.Variable,
		annotations:  vd.Annotations,
	}
	return nil
}

func (h *handler) parseVarArray(vd *fzn.VarDeclaration) error {
	id, err := h.claimID(vd.Identifier)
	if err != nil {
		return err
	}

	isDefined := false
	isIntroduced := false
	for _, ann := range vd.Annotations {
		switch ann.Identifier {
		case "is_defined_var":
			isDefined = true
		case "var_is_introduced":
			isIntroduced = true
		}
	}

	identifiers, err := basicExprToSliceIndentifiers(vd.Exprs)
	if err != nil {
		return err
	}

	ids := make([]int, vd.Array.End-vd.Array.Start+1)
	h.arrays[id] = array{ids: ids}

	if len(ids) != len(vd.Exprs) {
		return fmt.Errorf("number of expression do not match array index")
	}

	for _, identifier := range identifiers {
		id, err := h.claimID(identifier)
		if err != nil {
			return err
		}

		h.variables[id] = &Variable{
			isDefined:    isDefined,
			isIntroduced: isIntroduced,
			varType:      vd.Variable,
			annotations:  vd.Annotations,
		}
	}

	return nil
}
