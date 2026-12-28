// Command rcpsp solves Resource-Constrained Project Scheduling Problems (RCPSP)
// using YACS's explained linear precedences and TimeTableGHS cumulative propagator.
package main

import (
	"bytes"
	"flag"
	"fmt"
	"os"
	"time"

	"github.com/rhartert/yacs"
	"github.com/rhartert/yacs/examples/rcpsp/parsers"
)

func main() {
	useCPIP := flag.Bool("cpip", true, "enable CPIP conflict analysis")
	restarts := flag.Bool("restarts", true, "enable periodic conflict restarts (set false for static/fixed search with learned clauses)")
	timeout := flag.Duration("timeout", 0, "optional solve timeout (e.g. 10s)")
	brancherMode := flag.String("brancher", "alternating", "search heuristic: smallest-min, first-fail, lexicographic, vsids, or alternating")
	flag.Parse()

	if flag.NArg() != 1 {
		fmt.Fprintf(os.Stderr, "usage: rcpsp [flags] <instance.json>\n")
		os.Exit(2)
	}

	inst, err := loadInstance(flag.Arg(0))
	if err != nil {
		fmt.Fprintf(os.Stderr, "rcpsp: failed to load %s: %v\n", flag.Arg(0), err)
		os.Exit(1)
	}

	solver, starts, makespan, err := buildModel(inst, *useCPIP, *restarts, *timeout, *brancherMode)
	if err != nil {
		fmt.Fprintf(os.Stderr, "rcpsp: model error: %v\n", err)
		os.Exit(1)
	}

	start := time.Now()
	status := solver.Minimize(makespan, nil)
	elapsed := time.Since(start)
	stats := solver.Statistics()

	if status == yacs.Unsatisfiable {
		fmt.Printf("status=%s conflicts=%d decisions=%d elapsed=%s\n",
			status, stats.Conflicts, stats.Decisions, elapsed)
		return
	}

	if stats.Solutions > 0 {
		sol := solver.Solution()
		if err := verifySchedule(inst, sol, starts, makespan, status == yacs.Satisfiable); err != nil {
			fmt.Fprintf(os.Stderr, "rcpsp: invalid schedule: %v\n", err)
			os.Exit(1)
		}
		fmt.Printf("status=%s makespan=%d conflicts=%d decisions=%d propagations=%d elapsed=%s\n",
			status, sol.Value(makespan), stats.Conflicts, stats.Decisions, stats.Propagations, elapsed)
		return
	}

	fmt.Printf("status=%s conflicts=%d decisions=%d propagations=%d elapsed=%s\n",
		status, stats.Conflicts, stats.Decisions, stats.Propagations, elapsed)
}

func loadInstance(path string) (*parsers.Instance, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	return parsers.Parse(bytes.NewReader(data))
}

func buildModel(
	inst *parsers.Instance,
	useCPIP bool,
	restarts bool,
	timeout time.Duration,
	brancherMode string,
) (*yacs.Solver, []yacs.IntVar, yacs.IntVar, error) {
	opts := yacs.DefaultOptions
	opts.UseCPIP = useCPIP
	opts.DisableRestarts = !restarts
	if timeout > 0 {
		opts.Timeout = timeout
	}

	s := yacs.NewSolver(opts)
	horizon := int32(inst.Horizon)
	starts := make([]yacs.IntVar, len(inst.Tasks))
	for i, task := range inst.Tasks {
		maxStart := horizon - int32(task.Duration)
		if maxStart < 0 {
			return nil, nil, yacs.IntVar{}, fmt.Errorf("task %d duration %d exceeds horizon %d", i, task.Duration, inst.Horizon)
		}
		starts[i] = s.NewIntVar(0, maxStart)
	}
	makespan := s.NewIntVar(0, horizon)

	// Precedences: start[i] + dur[i] <= start[succ], and makespan >= start[i] + dur[i].
	for i, task := range inst.Tasks {
		dur := int32(task.Duration)
		for _, succ := range task.Successors {
			if err := s.AddLinearLE([]yacs.IntVar{starts[i], starts[succ].Negate()}, -dur); err != nil {
				return nil, nil, yacs.IntVar{}, err
			}
		}
		if err := s.AddLinearLE([]yacs.IntVar{starts[i], makespan.Negate()}, -dur); err != nil {
			return nil, nil, yacs.IntVar{}, err
		}
	}

	// Cumulative renewable resource constraints.
	for r, res := range inst.Resources {
		tasks := make([]yacs.Task, 0, len(inst.Tasks))
		for i, task := range inst.Tasks {
			if task.Duration <= 0 || r >= len(task.Demands) || task.Demands[r] <= 0 {
				continue
			}
			tasks = append(tasks, yacs.Task{
				Start:    starts[i],
				Duration: int32(task.Duration),
				Demand:   yacs.ConstVar(int32(task.Demands[r])),
			})
		}
		if len(tasks) == 0 {
			continue
		}
		if err := s.AddCumulative(tasks, yacs.ConstVar(int32(res.Capacity))); err != nil {
			return nil, nil, yacs.IntVar{}, err
		}
	}

	switch brancherMode {
	case "smallest-min":
		s.SetBrancher(yacs.NewSmallestMinBrancher(starts))
	case "first-fail":
		s.SetBrancher(yacs.NewFirstFailBrancher(starts))
	case "lexicographic":
		s.SetBrancher(yacs.NewLexicographicBrancher(starts))
	case "vsids":
		s.SetBrancher(yacs.NewVSIDSBrancher(opts.VariableDecay, opts.PhaseSaving))
	case "alternating":
		s.SetBrancher(yacs.NewAlternatingBrancher(
			yacs.NewSmallestMinBrancher(starts),
			yacs.NewVSIDSBrancher(opts.VariableDecay, opts.PhaseSaving),
		))
	default:
		return nil, nil, yacs.IntVar{}, fmt.Errorf("unknown brancher %q", brancherMode)
	}

	return s, starts, makespan, nil
}

func verifySchedule(
	inst *parsers.Instance,
	sol yacs.Solution,
	starts []yacs.IntVar,
	makespan yacs.IntVar,
	expectTightMakespan bool,
) error {
	ms := int(sol.Value(makespan))
	if ms < 0 || ms > inst.Horizon {
		return fmt.Errorf("makespan %d out of [0, %d]", ms, inst.Horizon)
	}

	taskStarts := make([]int, len(inst.Tasks))
	maxEnd := 0
	for i, task := range inst.Tasks {
		st := int(sol.Value(starts[i]))
		end := st + task.Duration
		if st < 0 || end > ms {
			return fmt.Errorf("task %d interval [%d, %d) exceeds [0, %d]", i, st, end, ms)
		}
		taskStarts[i] = st
		if end > maxEnd {
			maxEnd = end
		}
	}
	if expectTightMakespan && ms != maxEnd {
		return fmt.Errorf("makespan %d != max task completion %d", ms, maxEnd)
	}

	for i, task := range inst.Tasks {
		endI := taskStarts[i] + task.Duration
		for _, succ := range task.Successors {
			if endI > taskStarts[succ] {
				return fmt.Errorf("precedence violated: task %d ends at %d > task %d starts at %d",
					i, endI, succ, taskStarts[succ])
			}
		}
	}

	for r, res := range inst.Resources {
		for t := range ms {
			usage := 0
			for i, task := range inst.Tasks {
				if r < len(task.Demands) && taskStarts[i] <= t && t < taskStarts[i]+task.Duration {
					usage += task.Demands[r]
				}
			}
			if usage > res.Capacity {
				return fmt.Errorf("resource %d overloaded at t=%d: usage %d > capacity %d",
					r, t, usage, res.Capacity)
			}
		}
	}
	return nil
}
