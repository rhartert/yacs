package parsers

import (
	"encoding/json"
	"io"
)

type Instance struct {
	Tasks     []Task     `json:"tasks"`
	Resources []Resouces `json:"resources"`
	Horizon   int        `json:"horizon"`
}

type Task struct {
	Duration   int   `json:"duration"`
	Demands    []int `json:"demands"`
	Successors []int `json:"successors"`
}

type Resouces struct {
	Capacity int `json:"capacity"`
}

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
