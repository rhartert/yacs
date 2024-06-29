package fzn

import (
	"fmt"

	"github.com/rhartert/gofzn/fzn"
)

func (h *handler) parseSingleVar(vd *fzn.VarDeclaration) error {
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

	h.variables[vd.Identifier] = &Variable{
		isDefined:    isDefined,
		isIntroduced: isIntroduced,
		varType:      vd.Variable,
		annotations:  vd.Annotations,
	}
	return nil
}

func (h *handler) parseVarArray(vd *fzn.VarDeclaration) error {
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

	size := vd.Array.End - vd.Array.Start + 1
	if size != len(vd.Exprs) {
		return fmt.Errorf("number of expression do not match array index")
	}

	for _, id := range identifiers {
		h.variables[id] = &Variable{
			isDefined:    isDefined,
			isIntroduced: isIntroduced,
			varType:      vd.Variable,
			annotations:  vd.Annotations,
		}
	}

	h.arrays[vd.Identifier] = array{
		identifiers: identifiers,
		isVariable:  true,
	}
	return nil
}
