package fzn

import (
	"fmt"

	"github.com/rhartert/gofzn/fzn"
)

func annToDefinedVar(anns []fzn.Annotation) (string, error) {
	for _, ann := range anns {
		if ann.Identifier == "defines_var" {
			if len(ann.Parameters) != 1 {
				return "", fmt.Errorf("missing parameters")
			}
			if len(ann.Parameters[0]) == 0 {
				return "", fmt.Errorf("missing defined var identifier")
			}
			if ann.Parameters[0][0].VarID == nil {
				return "", fmt.Errorf("missing defined var identifier")
			}
			return *ann.Parameters[0][0].VarID, nil
		}
	}
	return "", nil
}
