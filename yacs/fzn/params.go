package fzn

import (
	"github.com/rhartert/gofzn/fzn"
)

func (h *handler) HandleParamDeclaration(pd *fzn.ParamDeclaration) error {
	if pd.Array != nil {
		return h.handleParamArray(pd)
	}
	id, err := h.claimID(pd.Identifier)
	if err != nil {
		return err
	}
	h.params[id] = param{
		ID:      pd.Identifier,
		Literal: pd.Literals[0],
	}
	return nil
}

func (h *handler) handleParamArray(pd *fzn.ParamDeclaration) error {
	id, err := h.claimID(pd.Identifier)
	if err != nil {
		return err
	}

	ids := make([]int, pd.Array.End-pd.Array.Start+1)
	h.arrays[id] = array{ids: ids}
	for i := range ids {
		id := h.nextID()
		ids[i] = id
		h.params[id] = param{
			ID:      pd.Identifier,
			Literal: pd.Literals[i-pd.Array.Start],
		}
	}
	return nil
}
