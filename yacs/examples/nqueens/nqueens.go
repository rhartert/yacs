package main

import (
	"fmt"
	"log"
	"os"
	"runtime/pprof"
	"time"

	"github.com/rhartert/yacs/yacs"
	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/search"
)

func main() {

	n := 14

	s := yacs.NewSover()

	columns := make([]core.VarIntSet, n)
	diagUp := make([]core.VarIntSet, n)
	diagDown := make([]core.VarIntSet, n)

	for i := range n {
		columns[i] = s.VarIntSet(0, n-1)
		diagUp[i] = s.Offset(columns[i], i)
		diagDown[i] = s.Offset(columns[i], -i)
	}

	s.AllDiff(columns)
	s.AllDiff(diagUp)
	s.AllDiff(diagDown)

	nSols := 0
	s.OnSolution(func() {
		nSols++
		// for r := range n {
		// 	sb := strings.Builder{}
		// 	for c := range n {
		// 		if columns[c].Min() == r {
		// 			sb.WriteString("X ")
		// 		} else {
		// 			sb.WriteString(". ")
		// 		}
		// 	}
		// 	fmt.Println(sb.String())
		// }
		// fmt.Println()
	})

	f, err := os.Create("cpuprof")
	if err != nil {
		log.Fatal(err)
	}
	pprof.StartCPUProfile(f)
	defer pprof.StopCPUProfile()

	tic := time.Now()

	h := search.NewBinaryIntSet(
		s.Trail,
		columns,
		func(i int) int { return columns[i].Size() },
		func(i int) int { return columns[i].Min() },
	)

	s.Solve(h)

	toc := time.Now()

	fmt.Println("nSols:", nSols)
	fmt.Println("Elapsed:", toc.Sub(tic).Seconds(), "sec")

	f2, err := os.Create("memprof")
	if err != nil {
		log.Fatal(err)
	}
	pprof.WriteHeapProfile(f2)
	f2.Close()
}
