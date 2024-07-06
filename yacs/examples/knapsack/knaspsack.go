package main

import (
	"bufio"
	"flag"
	"fmt"
	"log"
	"os"
	"runtime/pprof"
	"strconv"
	"strings"
	"time"

	"github.com/rhartert/yacs/yacs"
	"github.com/rhartert/yacs/yacs/constraints"
	"github.com/rhartert/yacs/yacs/core"
	"github.com/rhartert/yacs/yacs/search"
)

type instance struct {
	n       int
	capa    int
	weights []int
	values  []int
}

func parseInstance() (instance, error) {
	flag.Parse()
	if flag.NArg() < 1 {
		return instance{}, fmt.Errorf("missing instance file")
	}

	file, err := os.Open(flag.Arg(0))
	if err != nil {
		return instance{}, err
	}
	defer file.Close()

	scanner := bufio.NewScanner(file)

	// Parse the first line.
	line, err := parseNextLine(scanner)
	if err != nil {
		return instance{}, err
	}
	inst := instance{
		n:    line[0],
		capa: line[1],
	}

	for range inst.n {
		line, err := parseNextLine(scanner)
		if err != nil {
			return instance{}, err
		}

		inst.values = append(inst.values, line[0])
		inst.weights = append(inst.weights, line[1])
	}

	return inst, nil
}

func parseNextLine(scanner *bufio.Scanner) ([]int, error) {
	if !scanner.Scan() {
		return nil, fmt.Errorf("no line to parse")
	}
	ints := []int{}
	for _, p := range strings.Split(scanner.Text(), " ") {
		i, err := strconv.Atoi(p)
		if err != nil {
			return nil, err
		}
		ints = append(ints, i)
	}
	return ints, nil
}

func main() {
	inst, err := parseInstance()
	if err != nil {
		log.Fatal(err)
	}

	solver := yacs.NewSover()

	totalValue := 0
	for _, v := range inst.values {
		totalValue += v
	}

	value := solver.VarIntRange(0, totalValue)
	weight := solver.VarIntRange(0, inst.capa)
	inside := make([]core.VarBool, inst.n)
	for i := range inside {
		inside[i] = solver.VarBool()
	}

	fmt.Println(inst)

	solver.Add(constraints.NewSumBinaryBC(solver.Trail, inside, inst.values, value))
	solver.Add(constraints.NewSumBinaryBC(solver.Trail, inside, inst.weights, weight))

	vars := make([]core.VarIntSet, len(inside))
	for i, x := range inside {
		vars[i] = x.(core.VarIntSet)
	}

	h := search.NewBinaryIntSet(
		solver.Trail,
		vars,
		func(i int) int { return -(inst.values[i] * 100000) / inst.weights[i] },
		func(i int) int { return inside[i].Max() },
	)

	bestValue := value.Min()
	solver.OnSolution(func() {
		bestValue = value.Min()
		fmt.Println("New solution:", bestValue)
	})

	f, err := os.Create("cpuprof")
	if err != nil {
		log.Fatal(err)
	}
	pprof.StartCPUProfile(f)
	defer pprof.StopCPUProfile()

	tic := time.Now()

	for {
		stats := solver.SolveOne(h)
		if stats.Solutions == 1 {
			if value.UpdateMin(bestValue + 1) {
				continue
			}
		}

		toc := time.Now()
		fmt.Println("Optimal:   ", bestValue)
		fmt.Println("#Nodes:    ", stats.Nodes)
		fmt.Println("#Conflicts:", stats.Conflicts)
		fmt.Println("Elapsed:   ", toc.Sub(tic).Milliseconds(), "ms")
		break
	}
}
