// Command nqueens solves the N-Queens problem using YACS's AllDiff propagator
// and zero-allocation affine diagonal views.
package main

import (
	"flag"
	"fmt"
	"os"
	"time"

	"github.com/rhartert/yacs"
)

func main() {
	n := flag.Int("n", 8, "board size (number of queens)")
	all := flag.Bool("all", false, "enumerate all distinct solutions")
	useCPIP := flag.Bool("cpip", true, "enable CPIP conflict analysis")
	flag.Parse()

	if *n <= 0 {
		fmt.Fprintf(os.Stderr, "nqueens: -n must be positive, got %d\n", *n)
		os.Exit(2)
	}

	solver, queens, err := buildModel(*n, *useCPIP)
	if err != nil {
		fmt.Fprintf(os.Stderr, "nqueens: model error: %v\n", err)
		os.Exit(1)
	}

	start := time.Now()
	if *all {
		runAll(solver, queens, start)
		return
	}
	runOne(solver, queens, start)
}

func buildModel(n int, useCPIP bool) (*yacs.Solver, []yacs.IntVar, error) {
	opts := yacs.DefaultOptions
	opts.UseCPIP = useCPIP

	s := yacs.NewSolver(opts)
	queens := make([]yacs.IntVar, n)
	diagUp := make([]yacs.IntVar, n)
	diagDown := make([]yacs.IntVar, n)

	for i := range n {
		queens[i] = s.NewIntVar(0, int32(n-1))
		diagUp[i] = queens[i].OffsetBy(int32(i))
		diagDown[i] = queens[i].OffsetBy(-int32(i))
	}

	if err := s.AddAllDiff(queens); err != nil {
		return nil, nil, err
	}
	if err := s.AddAllDiff(diagUp); err != nil {
		return nil, nil, err
	}
	if err := s.AddAllDiff(diagDown); err != nil {
		return nil, nil, err
	}
	s.SetBrancher(yacs.NewAlternatingBrancher(
		yacs.NewFirstFailBrancher(queens),
		yacs.NewVSIDSBrancher(opts.VariableDecay, opts.PhaseSaving),
	))
	return s, queens, nil
}

func runAll(s *yacs.Solver, queens []yacs.IntVar, start time.Time) {
	count := 0
	status := s.SolveAll(queens, func(sol yacs.Solution) bool {
		if err := verifySolution(sol, queens); err != nil {
			fmt.Fprintf(os.Stderr, "nqueens: invalid solution #%d: %v\n", count+1, err)
			os.Exit(1)
		}
		count++
		return true
	})

	elapsed := time.Since(start)
	stats := s.Statistics()
	fmt.Printf("n=%d status=%s solutions=%d conflicts=%d decisions=%d propagations=%d elapsed=%s\n",
		len(queens), status, count, stats.Conflicts, stats.Decisions, stats.Propagations, elapsed)
}

func runOne(s *yacs.Solver, queens []yacs.IntVar, start time.Time) {
	status := s.Solve()
	elapsed := time.Since(start)
	stats := s.Statistics()

	if status == yacs.Satisfiable {
		sol := s.Solution()
		if err := verifySolution(sol, queens); err != nil {
			fmt.Fprintf(os.Stderr, "nqueens: invalid solution: %v\n", err)
			os.Exit(1)
		}
		if len(queens) <= 20 {
			printBoard(sol, queens)
		}
	}

	fmt.Printf("n=%d status=%s conflicts=%d decisions=%d propagations=%d elapsed=%s\n",
		len(queens), status, stats.Conflicts, stats.Decisions, stats.Propagations, elapsed)
}

func verifySolution(sol yacs.Solution, queens []yacs.IntVar) error {
	n := len(queens)
	cols := make([]int32, n)
	for i, q := range queens {
		c := sol.Value(q)
		if c < 0 || int(c) >= n {
			return fmt.Errorf("queen %d column %d out of [0, %d)", i, c, n)
		}
		cols[i] = c
	}

	for i := range n {
		for j := i + 1; j < n; j++ {
			if cols[i] == cols[j] {
				return fmt.Errorf("queens %d and %d share column %d", i, j, cols[i])
			}
			di := cols[i] - cols[j]
			if di < 0 {
				di = -di
			}
			if int(di) == j-i {
				return fmt.Errorf("queens %d (%d) and %d (%d) share diagonal", i, cols[i], j, cols[j])
			}
		}
	}
	return nil
}

func printBoard(sol yacs.Solution, queens []yacs.IntVar) {
	n := len(queens)
	row := make([]byte, 2*n-1)
	for _, q := range queens {
		col := int(sol.Value(q))
		for c := range n {
			if c > 0 {
				row[2*c-1] = ' '
			}
			if c == col {
				row[2*c] = 'Q'
			} else {
				row[2*c] = '.'
			}
		}
		fmt.Println(string(row))
	}
}
