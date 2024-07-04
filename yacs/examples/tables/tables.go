package main

import (
	"fmt"
	"log"
	"os"
	"runtime/pprof"
	"strings"
	"time"

	"github.com/rhartert/yacs/yacs"
	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/search"
)

func main() {

	s := yacs.NewSover()

	vars := make([]core.VarIntSet, 3)
	for i := range vars {
		vars[i] = s.VarIntSet(0, 5)
	}

	tuples := [][]int{
		{1, 2, 3},
		{1, 3, 2},
		{3, 1, 2},
		{2, 1, 3},
		{2, 3, 1},
		{3, 2, 1},
	}

	s.Table(vars, tuples)

	s.OnSolution(func() {
		sb := strings.Builder{}
		for _, x := range vars {
			sb.WriteString(fmt.Sprintf("%d ", x.Min()))
		}
		fmt.Println(sb.String())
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
		vars,
		func(i int) int { return vars[i].Size() },
		func(i int) int { return vars[i].Min() },
	)

	stats := s.Solve(h)

	toc := time.Now()

	fmt.Println("#Sols:     ", stats.Solutions)
	fmt.Println("#Nodes:    ", stats.Nodes)
	fmt.Println("#Conflicts:", stats.Conflicts)
	fmt.Println("Elapsed:   ", toc.Sub(tic).Milliseconds(), "ms")

	f2, err := os.Create("memprof")
	if err != nil {
		log.Fatal(err)
	}
	pprof.WriteHeapProfile(f2)
	f2.Close()
}
