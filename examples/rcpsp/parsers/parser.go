// Package parsers reads JSON-encoded RCPSP benchmark instances.
package parsers

import (
	"encoding/json"
	"io"
)

// Instance describes a Resource-Constrained Project Scheduling Problem (RCPSP)
// with fixed-duration tasks, precedence edges, and renewable resources.
type Instance struct {
	Tasks     []Task     `json:"tasks"`
	Resources []Resource `json:"resources"`
	Horizon   int        `json:"horizon"`
}

// Task describes a single non-preemptive project activity and its outgoing
// precedence edges (0-based indices into Instance.Tasks).
type Task struct {
	Duration   int   `json:"duration"`
	Demands    []int `json:"demands"`
	Successors []int `json:"successors"`
}

// Resource describes a renewable resource with constant capacity.
type Resource struct {
	Capacity int `json:"capacity"`
}

// Parse decodes a JSON-encoded RCPSP instance from r.
func Parse(r io.Reader) (*Instance, error) {
	b, err := io.ReadAll(r)
	if err != nil {
		return nil, err
	}
	inst := &Instance{}
	if err := json.Unmarshal(b, inst); err != nil {
		return nil, err
	}
	return inst, nil
}
