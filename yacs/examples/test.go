package main

import (
	"fmt"

	"github.com/rhartert/yacs/yacs"
	"github.com/rhartert/yacs/yacs/core/constraints"
)

func main() {

	s := yacs.NewSover()
	x1 := s.IntVar(0, 10)
	x2 := s.IntVar(2, 5)

	s.Add(constraints.NewLowerEqual(x1, x2, -1))

	s.OnSolution(func() {
		fmt.Println(x1, x2)
	})

	s.Solve()
}
