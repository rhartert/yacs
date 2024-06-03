package constraints

import (
	"github.com/rhartert/yacs/yacs/core"
)

type task struct {
	start *core.IntVar
	end   *core.IntVar
	need  *core.IntVar
}

type Cumulative struct {
	tasks []task
	capa  *core.IntVar
}

func (cumul *Cumulative) Init() bool {
	return cumul.Propagate()
}

func (cumul *Cumulative) Propagate() bool {
	return cumul.sweepLTR()
}

func (cumul *Cumulative) sweepLTR() bool {

	// Build the profile.

	return false
}
