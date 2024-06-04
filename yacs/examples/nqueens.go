package main

import (
	"fmt"
	"strings"
	"time"

	"github.com/rhartert/yacs/yacs"
	"github.com/rhartert/yacs/yacs/core"
)

func main() {

	n := 8

	s := yacs.NewSover()

	columns := make([]core.IntVar, n)
	diagUp := make([]core.IntVar, n)
	diagDown := make([]core.IntVar, n)

	for i := range n {
		columns[i] = s.IntVar(0, n-1)
		diagUp[i] = s.Offset(columns[i], i)
		diagDown[i] = s.Offset(columns[i], -i)
	}

	s.AllDiff(columns)
	s.AllDiff(diagUp)
	s.AllDiff(diagDown)

	nSols := 0
	s.OnSolution(func() {
		nSols++
		for r := range n {
			sb := strings.Builder{}
			for c := range n {
				if columns[c].Min() == r {
					sb.WriteString("X ")
				} else {
					sb.WriteString(". ")
				}
			}
			fmt.Println(sb.String())
		}
		fmt.Println()
	})

	tic := time.Now()
	s.Solve()
	toc := time.Now()

	fmt.Println("nSols:", nSols)
	fmt.Println("Elapsed:", toc.Sub(tic).Seconds(), "sec")
}
