package yacs_test

import (
	"bufio"
	"bytes"
	"cmp"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/rhartert/yacs"
	"github.com/rhartert/yacs/examples/rcpsp/parsers"
)

func TestNQueens(t *testing.T) {
	expectedCounts := []struct {
		n     int
		count int
	}{
		{n: 2, count: 0},
		{n: 3, count: 0},
		{n: 4, count: 2},
		{n: 5, count: 10},
		{n: 6, count: 4},
		{n: 7, count: 40},
		{n: 8, count: 92},
	}

	for _, tc := range expectedCounts {
		t.Run(fmt.Sprintf("all_n=%d", tc.n), func(t *testing.T) {
			s, queens := buildNQueens(t, tc.n, true)
			count := 0
			seen := make(map[string]bool)
			status := s.SolveAll(queens, func(sol yacs.Solution) bool {
				verifyNQueens(t, sol, queens)
				key := formatSolutionKey(sol, queens)
				if seen[key] {
					t.Fatalf("n=%d: duplicate solution %s", tc.n, key)
				}
				seen[key] = true
				count++
				return true
			})

			wantStatus := yacs.Satisfiable
			if tc.count == 0 {
				wantStatus = yacs.Unsatisfiable
			}
			if status != wantStatus {
				t.Fatalf("n=%d: SolveAll status = %s, want %s", tc.n, status, wantStatus)
			}
			if count != tc.count {
				t.Fatalf("n=%d: got %d solutions, want %d", tc.n, count, tc.count)
			}
		})
	}

	t.Run("single_n=30", func(t *testing.T) {
		s, queens := buildNQueens(t, 30, true)
		status := s.Solve()
		if status != yacs.Satisfiable {
			t.Fatalf("n=30: Solve status = %s, want satisfiable", status)
		}
		verifyNQueens(t, s.Solution(), queens)
	})
}

func TestKnapsackLowDimensionalExactOptima(t *testing.T) {
	instDir := filepath.Join("examples", "knapsack", "instances_01_KP", "low-dimensional")
	optDir := filepath.Join("examples", "knapsack", "instances_01_KP", "low-dimensional-optimum")

	entries, err := os.ReadDir(instDir)
	if err != nil {
		t.Fatalf("read knapsack instance dir: %v", err)
	}
	if len(entries) != 10 {
		t.Fatalf("expected 10 low-dimensional knapsack instances, found %d", len(entries))
	}

	for _, entry := range entries {
		if entry.IsDir() {
			continue
		}
		name := entry.Name()
		t.Run(name, func(t *testing.T) {
			inst := parseKnapsackFile(t, filepath.Join(instDir, name))
			wantRaw := readTrimmedFile(t, filepath.Join(optDir, name))

			status, gotVal, gotWeight := solveKnapsack(t, inst, true)
			if status != yacs.Satisfiable {
				t.Fatalf("%s: status = %s, want satisfiable", name, status)
			}
			if gotWeight > int64(inst.capacity) {
				t.Fatalf("%s: weight %d > capacity %d", name, gotWeight, inst.capacity)
			}
			assertKnapsackOptimum(t, name, gotVal, inst.scale, wantRaw)
		})
	}
}

func TestRCPSP(t *testing.T) {
	t.Run("test_a", func(t *testing.T) {
		inst := loadRCPSP(t, filepath.Join("examples", "rcpsp", "data", "test", "test_a.json"))
		status, sol, starts, makespan := solveRCPSP(t, inst, true, 5*time.Second)
		if status != yacs.Satisfiable {
			t.Fatalf("test_a: status = %s, want satisfiable", status)
		}
		verifyRCPSPSchedule(t, inst, sol, starts, makespan, true)
		if got := sol.Value(makespan); got != 4 {
			t.Fatalf("test_a: makespan = %d, want 4", got)
		}
	})

	for i := 1; i <= 10; i++ {
		name := fmt.Sprintf("j301_%d.json", i)
		t.Run(name, func(t *testing.T) {
			inst := loadRCPSP(t, filepath.Join("examples", "rcpsp", "data", "j30", name))
			status, sol, starts, makespan := solveRCPSP(t, inst, true, 5*time.Second)
			if status != yacs.Satisfiable {
				t.Fatalf("%s: status = %s, want satisfiable", name, status)
			}
			verifyRCPSPSchedule(t, inst, sol, starts, makespan, true)
		})
	}
}

func TestRCPSPExactMakespanRegression(t *testing.T) {
	cases := []struct {
		path string
		want int32
	}{
		{filepath.Join("examples", "rcpsp", "data", "j30", "j301_1.json"), 43},
		{filepath.Join("examples", "rcpsp", "data", "j30", "j301_2.json"), 47},
		{filepath.Join("examples", "rcpsp", "data", "j30", "j301_3.json"), 47},
		{filepath.Join("examples", "rcpsp", "data", "j30", "j301_4.json"), 62},
		{filepath.Join("examples", "rcpsp", "data", "j30", "j301_5.json"), 39},
		{filepath.Join("examples", "rcpsp", "data", "j30", "j301_6.json"), 48},
		{filepath.Join("examples", "rcpsp", "data", "j30", "j301_7.json"), 60},
		{filepath.Join("examples", "rcpsp", "data", "j30", "j301_8.json"), 53},
		{filepath.Join("examples", "rcpsp", "data", "j30", "j301_9.json"), 49},
		{filepath.Join("examples", "rcpsp", "data", "j30", "j301_10.json"), 45},
		{filepath.Join("examples", "rcpsp", "data", "j30", "j3029_1.json"), 85},
		{filepath.Join("examples", "rcpsp", "data", "j120", "j1209_1.json"), 88},
	}

	for _, tc := range cases {
		t.Run(filepath.Base(tc.path), func(t *testing.T) {
			inst := loadRCPSP(t, tc.path)
			st, sol, starts, ms, _ := solveRCPSPWithOptions(t, inst, true, false, 10*time.Second, "alternating")
			if st != yacs.Satisfiable {
				t.Fatalf("%s: status = %s, want satisfiable", tc.path, st)
			}
			verifyRCPSPSchedule(t, inst, sol, starts, ms, true)
			if got := sol.Value(ms); got != tc.want {
				t.Fatalf("%s: makespan = %d, want %d", tc.path, got, tc.want)
			}
		})
	}
}

func BenchmarkRCPSP(b *testing.B) {
	cases := []struct {
		name         string
		path         string
		maxConflicts int64
		wantMS       int32 // 0 means fixed-budget (don't require optimal)
	}{
		{"j3013_1_10k", filepath.Join("examples", "rcpsp", "data", "j30", "j3013_1.json"), 10000, 0},
		{"j609_1_10k", filepath.Join("examples", "rcpsp", "data", "j60", "j609_1.json"), 10000, 0},
		{"j6013_1_10k", filepath.Join("examples", "rcpsp", "data", "j60", "j6013_1.json"), 10000, 0},
		{"j1201_1_10k", filepath.Join("examples", "rcpsp", "data", "j120", "j1201_1.json"), 10000, 0},
		{"j1201_2_10k", filepath.Join("examples", "rcpsp", "data", "j120", "j1201_2.json"), 10000, 0},
		{"j3029_1_opt", filepath.Join("examples", "rcpsp", "data", "j30", "j3029_1.json"), 0, 85},
		{"j1209_1_opt", filepath.Join("examples", "rcpsp", "data", "j120", "j1209_1.json"), 0, 88},
	}

	for _, tc := range cases {
		data, err := os.ReadFile(tc.path)
		if err != nil {
			b.Fatalf("read %s: %v", tc.path, err)
		}
		inst, err := parsers.Parse(bytes.NewReader(data))
		if err != nil {
			b.Fatalf("parse %s: %v", tc.path, err)
		}
		b.Run(tc.name, func(b *testing.B) {
			var totalConflicts, totalProps uint64
			for b.Loop() {
				s, _, ms := buildRCPSPBenchmarkSolver(b, inst, tc.maxConflicts)
				st := s.Minimize(ms, nil)
				if tc.wantMS > 0 && (st != yacs.Satisfiable || s.Value(ms) != tc.wantMS) {
					b.Fatalf("%s: got (%s, %d), want (satisfiable, %d)", tc.name, st, s.Value(ms), tc.wantMS)
				}
				stats := s.Statistics()
				totalConflicts += stats.Conflicts
				totalProps += stats.Propagations
			}
			sec := b.Elapsed().Seconds()
			if sec > 0 {
				b.ReportMetric(float64(totalConflicts)/sec, "conflicts/s")
				b.ReportMetric(float64(totalProps)/sec, "props/s")
			}
		})
	}
}

func buildRCPSPBenchmarkSolver(b *testing.B, inst *parsers.Instance, maxConflicts int64) (*yacs.Solver, []yacs.IntVar, yacs.IntVar) {
	b.Helper()
	opts := yacs.DefaultOptions
	opts.UseCPIP = true
	opts.MaxConflicts = maxConflicts
	s := yacs.NewSolver(opts)
	horizon := int32(inst.Horizon)
	starts := make([]yacs.IntVar, len(inst.Tasks))
	for i, task := range inst.Tasks {
		starts[i] = s.NewIntVar(0, horizon-int32(task.Duration))
	}
	makespan := s.NewIntVar(0, horizon)
	for i, task := range inst.Tasks {
		dur := int32(task.Duration)
		for _, succ := range task.Successors {
			if err := s.AddLinearLE([]yacs.IntVar{starts[i], starts[succ].Negate()}, -dur); err != nil {
				b.Fatal(err)
			}
		}
		if err := s.AddLinearLE([]yacs.IntVar{starts[i], makespan.Negate()}, -dur); err != nil {
			b.Fatal(err)
		}
	}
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
		if len(tasks) > 0 {
			if err := s.AddCumulative(tasks, yacs.ConstVar(int32(res.Capacity))); err != nil {
				b.Fatal(err)
			}
		}
	}
	s.SetBrancher(yacs.NewAlternatingBrancher(
		yacs.NewSmallestMinBrancher(starts),
		yacs.NewVSIDSBrancher(opts.VariableDecay, opts.PhaseSaving),
	))
	return s, starts, makespan
}

func TestFixedSearchNQueensAndRCPSP(t *testing.T) {
	t.Run("nqueens_lexicographic_order", func(t *testing.T) {
		const n = 6
		opts := yacs.DefaultOptions
		opts.DisableRestarts = true
		opts.InitialRestartConflicts = 2
		opts.RestartConflictsInc = 2
		s := yacs.NewSolver(opts)

		queens := make([]yacs.IntVar, n)
		diagUp := make([]yacs.IntVar, n)
		diagDown := make([]yacs.IntVar, n)
		for i := range n {
			queens[i] = s.NewIntVar(0, n-1)
			diagUp[i] = queens[i].OffsetBy(int32(i))
			diagDown[i] = queens[i].OffsetBy(-int32(i))
		}
		if err := s.AddAllDiff(queens); err != nil {
			t.Fatal(err)
		}
		if err := s.AddAllDiff(diagUp); err != nil {
			t.Fatal(err)
		}
		if err := s.AddAllDiff(diagDown); err != nil {
			t.Fatal(err)
		}
		s.SetBrancher(yacs.NewLexicographicBrancher(queens))

		var sols [][]int32
		st := s.SolveAll(queens, func(sol yacs.Solution) bool {
			verifyNQueens(t, sol, queens)
			row := make([]int32, n)
			for i, q := range queens {
				row[i] = sol.Value(q)
			}
			sols = append(sols, row)
			return true
		})
		if st != yacs.Satisfiable {
			t.Fatalf("n=6 fixed-search status = %s, want satisfiable", st)
		}
		if s.Statistics().Restarts != 0 {
			t.Fatalf("Restarts = %d, want 0", s.Statistics().Restarts)
		}
		if len(sols) != 4 {
			t.Fatalf("got %d solutions, want 4", len(sols))
		}
		for i := 1; i < len(sols); i++ {
			if slices.Compare(sols[i-1], sols[i]) >= 0 {
				t.Fatalf("solutions out of lexicographic order at %d: %v >= %v", i, sols[i-1], sols[i])
			}
		}
	})

	for i := 1; i <= 5; i++ {
		name := fmt.Sprintf("j301_%d.json", i)
		t.Run("rcpsp_"+name, func(t *testing.T) {
			inst := loadRCPSP(t, filepath.Join("examples", "rcpsp", "data", "j30", name))
			baseSt, baseSol, baseStarts, baseMS, _ := solveRCPSPWithOptions(t, inst, true, false, 5*time.Second, "alternating")
			if baseSt != yacs.Satisfiable {
				t.Fatalf("%s default: status = %s, want satisfiable", name, baseSt)
			}
			verifyRCPSPSchedule(t, inst, baseSol, baseStarts, baseMS, true)
			wantMS := baseSol.Value(baseMS)

			st, sol, starts, ms, stats := solveRCPSPWithOptions(t, inst, true, true, 5*time.Second, "smallest-min")
			if st != yacs.Satisfiable {
				t.Fatalf("%s smallest-min (no-restart): status = %s, want satisfiable", name, st)
			}
			if stats.Restarts != 0 {
				t.Fatalf("%s smallest-min (no-restart): Restarts = %d, want 0", name, stats.Restarts)
			}
			verifyRCPSPSchedule(t, inst, sol, starts, ms, true)
			if gotMS := sol.Value(ms); gotMS != wantMS {
				t.Fatalf("%s smallest-min (no-restart): makespan = %d, want %d", name, gotMS, wantMS)
			}
		})
	}
}

func TestDifferential1UIPvsCPIP(t *testing.T) {
	t.Run("nqueens", func(t *testing.T) {
		for _, n := range []int{3, 4, 5, 6, 7, 8} {
			var counts [2]int
			var statuses [2]yacs.Status
			for idx, useCPIP := range []bool{false, true} {
				s, queens := buildNQueens(t, n, useCPIP)
				statuses[idx] = s.SolveAll(queens, func(sol yacs.Solution) bool {
					verifyNQueens(t, sol, queens)
					counts[idx]++
					return true
				})
			}
			if statuses[0] != statuses[1] || counts[0] != counts[1] {
				t.Fatalf("nqueens n=%d mismatch: 1UIP=(%s,%d) CPIP=(%s,%d)",
					n, statuses[0], counts[0], statuses[1], counts[1])
			}
		}
	})

	t.Run("knapsack", func(t *testing.T) {
		instDir := filepath.Join("examples", "knapsack", "instances_01_KP", "low-dimensional")
		names := []string{
			"f1_l-d_kp_10_269",
			"f2_l-d_kp_20_878",
			"f3_l-d_kp_4_20",
			"f4_l-d_kp_4_11",
			"f5_l-d_kp_15_375",
			"f6_l-d_kp_10_60",
			"f7_l-d_kp_7_50",
			"f9_l-d_kp_5_80",
			"f10_l-d_kp_20_879",
		}
		for _, name := range names {
			inst := parseKnapsackFile(t, filepath.Join(instDir, name))
			st1, val1, _ := solveKnapsack(t, inst, false)
			st2, val2, _ := solveKnapsack(t, inst, true)
			if st1 != st2 || val1 != val2 {
				t.Fatalf("knapsack %s mismatch: 1UIP=(%s,%d) CPIP=(%s,%d)", name, st1, val1, st2, val2)
			}
		}
	})

	t.Run("rcpsp", func(t *testing.T) {
		paths := []string{
			filepath.Join("examples", "rcpsp", "data", "test", "test_a.json"),
			filepath.Join("examples", "rcpsp", "data", "j30", "j301_1.json"),
			filepath.Join("examples", "rcpsp", "data", "j30", "j301_2.json"),
			filepath.Join("examples", "rcpsp", "data", "j30", "j301_5.json"),
			filepath.Join("examples", "rcpsp", "data", "j30", "j301_9.json"),
		}
		for _, path := range paths {
			inst := loadRCPSP(t, path)
			st1, sol1, starts1, ms1 := solveRCPSP(t, inst, false, 5*time.Second)
			st2, sol2, starts2, ms2 := solveRCPSP(t, inst, true, 5*time.Second)
			if st1 != yacs.Satisfiable || st2 != yacs.Satisfiable {
				t.Fatalf("rcpsp %s: 1UIP=%s CPIP=%s, want both satisfiable", path, st1, st2)
			}
			verifyRCPSPSchedule(t, inst, sol1, starts1, ms1, true)
			verifyRCPSPSchedule(t, inst, sol2, starts2, ms2, true)
			if sol1.Value(ms1) != sol2.Value(ms2) {
				t.Fatalf("rcpsp %s makespan mismatch: 1UIP=%d CPIP=%d", path, sol1.Value(ms1), sol2.Value(ms2))
			}
		}
	})

	t.Run("random_multi_constraint_csps", func(t *testing.T) {
		for seed := range 40 {
			data := deterministicBytes(uint64(seed+1)*0x9e3779b97f4a7c15, 48)
			spec, ok := decodeCSP(data)
			if !ok {
				continue
			}
			runCSPCheck(t, spec, fmt.Sprintf("seed=%d", seed))
		}
	})
}

func TestAssumptionsSolveAllAndTelemetry(t *testing.T) {
	t.Run("assumptions_and_unsat_core", func(t *testing.T) {
		s := yacs.NewSolver()
		x := s.NewIntVar(0, 4)
		y := s.NewIntVar(0, 4)
		z := s.NewIntVar(0, 4)
		b := s.NewBoolVar()

		if err := s.AddAllDiff([]yacs.IntVar{x, y, z}); err != nil {
			t.Fatal(err)
		}
		if err := s.AddLinearLE([]yacs.IntVar{x, y}, 3); err != nil {
			t.Fatal(err)
		}
		if err := s.AddReifiedEQ(b, z, yacs.ConstVar(4), 0); err != nil {
			t.Fatal(err)
		}
		if err := s.AddHalfReifiedLE(b.True(), x, z, 0); err != nil {
			t.Fatal(err)
		}
		if !s.AddNogood(x.EQ(4), y.EQ(4)) {
			t.Fatal("AddNogood unexpectedly failed at root")
		}
		if s.NumVars() != 4 || s.Engine() == nil {
			t.Fatalf("unexpected solver metadata: NumVars=%d Engine=%v", s.NumVars(), s.Engine())
		}

		// Satisfiable assumptions must hold in the returned solution.
		satAssumps := []yacs.Predicate{x.EQ(1), b.True()}
		st, core := s.SolveWithAssumptions(satAssumps)
		if st != yacs.Satisfiable || len(core) != 0 {
			t.Fatalf("SAT assumptions = (%s, %v), want (satisfiable, empty)", st, core)
		}
		vx, vy, vz, vb := s.Value(x), s.Value(y), s.Value(z), s.BoolValue(b)
		if vx != 1 || !vb || vz != 4 || vy < 0 || vy > 4 || vy == vx || vy == vz || vx+vy > 3 {
			t.Fatalf("solution violates assumptions or model constraints: x=%d y=%d z=%d b=%v",
				vx, vy, vz, vb)
		}

		// Unsatisfiable assumptions (x >= 2 and y >= 2 violates x + y <= 3), with unrelated z == 4.
		unsatAssumps := []yacs.Predicate{b.True(), x.GE(2), y.GE(2)}
		st, core = s.SolveWithAssumptions(unsatAssumps)
		if st != yacs.Unsatisfiable {
			t.Fatalf("UNSAT assumptions status = %s, want unsatisfiable", st)
		}
		if len(core) == 0 {
			t.Fatalf("expected non-empty UNSAT core")
		}
		assumpSet := make(map[yacs.Predicate]bool, len(unsatAssumps))
		for _, p := range unsatAssumps {
			assumpSet[p] = true
		}
		for _, p := range core {
			if !assumpSet[p] {
				t.Fatalf("core predicate %s is not in assumptions %v", p, unsatAssumps)
			}
		}
		// Core soundness: solving under only the returned core must remain UNSAT.
		coreStatus, _ := s.SolveWithAssumptions(core)
		if coreStatus != yacs.Unsatisfiable {
			t.Fatalf("solving under returned UNSAT core %v gave %s, want unsatisfiable", core, coreStatus)
		}
		// Permanent model must remain satisfiable once assumptions are cleared.
		if postStatus := s.Solve(); postStatus != yacs.Satisfiable {
			t.Fatalf("Solve after UNSAT assumptions = %s, want satisfiable", postStatus)
		}
	})

	t.Run("solve_all_projection_and_early_stop", func(t *testing.T) {
		s := yacs.NewSolver()
		x := s.NewIntVar(0, 2)
		y := s.NewIntVar(0, 2)
		_ = s.NewIntVar(0, 2) // unconstrained variable excluded from projection
		if err := s.AddNotEqual(x, y); err != nil {
			t.Fatal(err)
		}
		// Project onto (x, y): 3*2 = 6 distinct pairs regardless of z.
		seen := make(map[[2]int32]bool, 6)
		st := s.SolveAll([]yacs.IntVar{x, y}, func(sol yacs.Solution) bool {
			vx, vy := sol.Value(x), sol.Value(y)
			if vx < 0 || vx > 2 || vy < 0 || vy > 2 || vx == vy {
				t.Fatalf("invalid solution x=%d y=%d", vx, vy)
			}
			pair := [2]int32{vx, vy}
			if seen[pair] {
				t.Fatalf("duplicate projected solution (%d, %d)", vx, vy)
			}
			seen[pair] = true
			return true
		})
		if st != yacs.Satisfiable || len(seen) != 6 {
			t.Fatalf("SolveAll projected = (%s, %d distinct pairs), want (satisfiable, 6)", st, len(seen))
		}

		// Early stop after 2 solutions.
		s2 := yacs.NewSolver()
		a := s2.NewIntVar(0, 4)
		s2.SetBrancher(yacs.NewLexicographicBrancher([]yacs.IntVar{a}))
		stoppedAfter := 0
		st2 := s2.SolveAll(nil, func(_ yacs.Solution) bool {
			stoppedAfter++
			return stoppedAfter < 2
		})
		if st2 != yacs.Satisfiable || stoppedAfter != 2 {
			t.Fatalf("SolveAll early stop = (%s, %d), want (satisfiable, 2)", st2, stoppedAfter)
		}
	})

	t.Run("telemetry_events_and_branchers", func(t *testing.T) {
		var events []yacs.SearchEvent
		opts := yacs.DefaultOptions
		opts.InitialRestartConflicts = 5
		opts.RestartConflictsInc = 5
		opts.ConflictBeforeReduce = 10
		opts.ConflictBeforeReduceInc = 10
		opts.OnEvent = func(ev yacs.SearchEvent) {
			events = append(events, ev)
		}

		s := yacs.NewSolver(opts)
		xs := make([]yacs.IntVar, 5)
		for i := range xs {
			xs[i] = s.NewIntVar(0, 4)
		}
		obj := s.NewIntVar(0, 20)
		if err := s.AddAllDiff(xs); err != nil {
			t.Fatal(err)
		}
		terms := append(slices.Clone(xs), obj.Negate())
		if err := s.AddLinearEQ(terms, 0); err != nil {
			t.Fatal(err)
		}
		if !s.PostRoot(xs[0].GE(1)) {
			t.Fatalf("PostRoot unexpectedly failed")
		}
		s.SetBrancher(yacs.NewAlternatingBrancher(
			yacs.NewSmallestMinBrancher(xs),
			yacs.NewVSIDSBrancher(opts.VariableDecay, true),
		))

		st := s.Minimize(obj, nil)
		if st != yacs.Satisfiable {
			t.Fatalf("Minimize status = %s, want satisfiable", st)
		}
		if got := s.Value(obj); got != 10 {
			t.Fatalf("sum of AllDiff(0..4) = %d, want 10", got)
		}
		if len(events) < 3 {
			t.Fatalf("expected at least 3 telemetry events, got %d", len(events))
		}
		if events[0].Kind != yacs.EventStart {
			t.Fatalf("first event = %s, want start", events[0].Kind)
		}
		last := events[len(events)-1]
		if last.Kind != yacs.EventFinish || last.Status != yacs.Satisfiable {
			t.Fatalf("last event = (%s, %s), want (finish, satisfiable)", last.Kind, last.Status)
		}

		seenSol := false
		for _, ev := range events {
			if ev.Kind == yacs.EventSolution {
				seenSol = true
				if !ev.HasObjective {
					t.Fatalf("EventSolution during Minimize missing HasObjective")
				}
			}
		}
		if !seenSol {
			t.Fatalf("no EventSolution emitted during Minimize")
		}
		stats := s.Statistics()
		if stats.Solutions == 0 || last.Conflicts != stats.Conflicts {
			t.Fatalf("telemetry/stats mismatch: stats=%+v last=%+v", stats, last)
		}
	})
}

func FuzzYACS(f *testing.F) {
	// Seed corpus spanning all supported constraint families.
	f.Add([]byte{3, 2, 3, 6, 0, 1, 2, 5, 1, 0, 2, 3, 2, 0, 1, 2, 4, 0, 1, 2, 6, 0, 1, 2, 7, 1, 0, 2})
	f.Add([]byte{4, 3, 3, 8, 3, 0, 1, 2, 5, 0, 1, 2, 0, 2, 3, 4, 1, 0, 3, 2, 8, 0, 1, 2, 9, 1, 0, 2, 7, 2, 1, 3})
	f.Add([]byte{5, 2, 2, 5, 5, 0, 1, 2, 5, 1, 2, 3, 0, 0, 4, 6, 6, 0, 1, 2, 7, 0, 1, 2})

	f.Fuzz(func(t *testing.T, data []byte) {
		spec, ok := decodeCSP(data)
		if !ok {
			return
		}
		runCSPCheck(t, spec, "fuzz")
	})
}

// ---------------------------------------------------------------------------
// N-Queens helpers
// ---------------------------------------------------------------------------

func buildNQueens(t *testing.T, n int, useCPIP bool) (*yacs.Solver, []yacs.IntVar) {
	t.Helper()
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
		t.Fatal(err)
	}
	if err := s.AddAllDiff(diagUp); err != nil {
		t.Fatal(err)
	}
	if err := s.AddAllDiff(diagDown); err != nil {
		t.Fatal(err)
	}
	s.SetBrancher(yacs.NewAlternatingBrancher(
		yacs.NewFirstFailBrancher(queens),
		yacs.NewVSIDSBrancher(opts.VariableDecay, opts.PhaseSaving),
	))
	return s, queens
}

func verifyNQueens(t *testing.T, sol yacs.Solution, queens []yacs.IntVar) {
	t.Helper()
	n := len(queens)
	cols := make([]int32, n)
	for i, q := range queens {
		c := sol.Value(q)
		if c < 0 || int(c) >= n {
			t.Fatalf("queen %d column %d out of [0, %d)", i, c, n)
		}
		cols[i] = c
	}
	for i := range n {
		for j := i + 1; j < n; j++ {
			if cols[i] == cols[j] {
				t.Fatalf("queens %d and %d share column %d", i, j, cols[i])
			}
			diff := cols[i] - cols[j]
			if diff < 0 {
				diff = -diff
			}
			if int(diff) == j-i {
				t.Fatalf("queens %d (%d) and %d (%d) share diagonal", i, cols[i], j, cols[j])
			}
		}
	}
}

func formatSolutionKey(sol yacs.Solution, vars []yacs.IntVar) string {
	var b strings.Builder
	for i, v := range vars {
		if i > 0 {
			b.WriteByte(',')
		}
		b.WriteString(strconv.Itoa(int(sol.Value(v))))
	}
	return b.String()
}

// ---------------------------------------------------------------------------
// Knapsack helpers
// ---------------------------------------------------------------------------

type knapsackInstance struct {
	capacity int32
	values   []int32
	weights  []int32
	scale    int64
}

func solveKnapsack(t *testing.T, inst *knapsackInstance, useCPIP bool) (yacs.Status, int64, int64) {
	t.Helper()
	opts := yacs.DefaultOptions
	opts.UseCPIP = useCPIP

	s := yacs.NewSolver(opts)
	n := len(inst.values)
	items := make([]yacs.BoolVar, n)
	weightTerms := make([]yacs.IntVar, n)
	valueTerms := make([]yacs.IntVar, 0, n+1)

	var totalVal int64
	for i := range n {
		items[i] = s.NewBoolVar()
		weightTerms[i] = items[i].IntVar().ScaleBy(inst.weights[i])
		valueTerms = append(valueTerms, items[i].IntVar().ScaleBy(inst.values[i]))
		totalVal += int64(inst.values[i])
	}
	obj := s.NewIntVar(0, int32(totalVal))
	valueTerms = append(valueTerms, obj.Negate())

	if err := s.AddLinearLE(weightTerms, inst.capacity); err != nil {
		t.Fatal(err)
	}
	if err := s.AddLinearEQ(valueTerms, 0); err != nil {
		t.Fatal(err)
	}

	// Pareto dominance and identical-item symmetry breaking.
	for a := range n {
		for b := range n {
			if a == b {
				continue
			}
			better := inst.values[a] >= inst.values[b] && inst.weights[a] <= inst.weights[b]
			tie := inst.values[a] == inst.values[b] && inst.weights[a] == inst.weights[b]
			if better && (!tie || a < b) {
				s.AddNogood(items[b].True(), items[a].False())
			}
		}
	}

	order := make([]int, n)
	for i := range n {
		order[i] = i
	}
	slices.SortStableFunc(order, func(a, b int) int {
		lhs := int64(inst.values[a]) * int64(inst.weights[b])
		rhs := int64(inst.values[b]) * int64(inst.weights[a])
		if lhs != rhs {
			return cmp.Compare(rhs, lhs)
		}
		return cmp.Compare(inst.values[b], inst.values[a])
	})
	decVars := make([]yacs.IntVar, n)
	for i, idx := range order {
		decVars[i] = items[idx].IntVar().Negate()
	}
	s.SetBrancher(yacs.NewLexicographicBrancher(decVars))

	status := s.Maximize(obj, nil)
	if status != yacs.Satisfiable {
		return status, 0, 0
	}

	sol := s.Solution()
	var sumVal, sumWeight int64
	for i, b := range items {
		if sol.BoolValue(b) {
			sumVal += int64(inst.values[i])
			sumWeight += int64(inst.weights[i])
		}
	}
	if int64(sol.Value(obj)) != sumVal {
		t.Fatalf("objective %d != sum of selected item values %d", sol.Value(obj), sumVal)
	}
	return status, sumVal, sumWeight
}

func parseKnapsackFile(t *testing.T, path string) *knapsackInstance {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}

	var lines [][]string
	sc := bufio.NewScanner(bytes.NewReader(data))
	for sc.Scan() {
		fields := strings.Fields(sc.Text())
		if len(fields) > 0 {
			lines = append(lines, fields)
		}
	}
	if err := sc.Err(); err != nil {
		t.Fatalf("scan %s: %v", path, err)
	}

	n, err := strconv.Atoi(lines[0][0])
	if err != nil {
		t.Fatalf("%s: bad item count %q: %v", path, lines[0][0], err)
	}

	maxFrac := decimalPlaces(lines[0][1])
	for i := 1; i <= n; i++ {
		maxFrac = max(maxFrac, decimalPlaces(lines[i][0]), decimalPlaces(lines[i][1]))
	}
	scale := int64Pow10(maxFrac)

	capVal := parseScaledDecimal(t, lines[0][1], maxFrac)
	values := make([]int32, n)
	weights := make([]int32, n)
	for i := range n {
		values[i] = parseScaledDecimal(t, lines[i+1][0], maxFrac)
		weights[i] = parseScaledDecimal(t, lines[i+1][1], maxFrac)
	}
	return &knapsackInstance{
		capacity: capVal,
		values:   values,
		weights:  weights,
		scale:    scale,
	}
}

func assertKnapsackOptimum(t *testing.T, name string, gotScaled, scale int64, wantRaw string) {
	t.Helper()
	if scale == 1 {
		want, err := strconv.ParseInt(wantRaw, 10, 64)
		if err != nil {
			t.Fatalf("%s: parse integer optimum %q: %v", name, wantRaw, err)
		}
		if gotScaled != want {
			t.Fatalf("%s: optimal value = %d, want %d", name, gotScaled, want)
		}
		return
	}

	wantFloat, err := strconv.ParseFloat(wantRaw, 64)
	if err != nil {
		t.Fatalf("%s: parse float optimum %q: %v", name, wantRaw, err)
	}
	gotFloat := float64(gotScaled) / float64(scale)
	if math.Abs(gotFloat-wantFloat) > 1e-4 {
		t.Fatalf("%s: optimal value = %.6f, want %s", name, gotFloat, wantRaw)
	}
}

func readTrimmedFile(t *testing.T, path string) string {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	return strings.TrimSpace(string(b))
}

func decimalPlaces(s string) int {
	_, frac, ok := strings.Cut(s, ".")
	if !ok {
		return 0
	}
	return len(strings.TrimRight(frac, "0"))
}

func parseScaledDecimal(t *testing.T, s string, decimals int) int32 {
	t.Helper()
	wholeStr, fracStr, hasDot := strings.Cut(s, ".")
	whole, err := strconv.ParseInt(wholeStr, 10, 64)
	if err != nil {
		t.Fatalf("parse decimal %q: %v", s, err)
	}
	var frac int64
	if hasDot {
		fracStr = strings.TrimRight(fracStr, "0")
		padded := fracStr + strings.Repeat("0", decimals-len(fracStr))
		if len(padded) > 0 {
			frac, err = strconv.ParseInt(padded, 10, 64)
			if err != nil {
				t.Fatalf("parse fractional %q: %v", s, err)
			}
		}
	}
	return int32(whole*int64Pow10(decimals) + frac)
}

func int64Pow10(exp int) int64 {
	res := int64(1)
	for range exp {
		res *= 10
	}
	return res
}

// ---------------------------------------------------------------------------
// RCPSP helpers
// ---------------------------------------------------------------------------

func loadRCPSP(t *testing.T, path string) *parsers.Instance {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read %s: %v", path, err)
	}
	inst, err := parsers.Parse(bytes.NewReader(data))
	if err != nil {
		t.Fatalf("parse %s: %v", path, err)
	}
	return inst
}

func solveRCPSP(
	t *testing.T,
	inst *parsers.Instance,
	useCPIP bool,
	timeout time.Duration,
) (yacs.Status, yacs.Solution, []yacs.IntVar, yacs.IntVar) {
	t.Helper()
	st, sol, starts, ms, _ := solveRCPSPWithOptions(t, inst, useCPIP, false, timeout, "alternating")
	return st, sol, starts, ms
}

func solveRCPSPWithOptions(
	t *testing.T,
	inst *parsers.Instance,
	useCPIP bool,
	disableRestarts bool,
	timeout time.Duration,
	brancherMode string,
) (yacs.Status, yacs.Solution, []yacs.IntVar, yacs.IntVar, yacs.Statistics) {
	t.Helper()
	opts := yacs.DefaultOptions
	opts.UseCPIP = useCPIP
	opts.DisableRestarts = disableRestarts
	opts.Timeout = timeout

	s := yacs.NewSolver(opts)
	horizon := int32(inst.Horizon)
	starts := make([]yacs.IntVar, len(inst.Tasks))
	for i, task := range inst.Tasks {
		starts[i] = s.NewIntVar(0, horizon-int32(task.Duration))
	}
	makespan := s.NewIntVar(0, horizon)

	for i, task := range inst.Tasks {
		dur := int32(task.Duration)
		for _, succ := range task.Successors {
			if err := s.AddLinearLE([]yacs.IntVar{starts[i], starts[succ].Negate()}, -dur); err != nil {
				t.Fatal(err)
			}
		}
		if err := s.AddLinearLE([]yacs.IntVar{starts[i], makespan.Negate()}, -dur); err != nil {
			t.Fatal(err)
		}
	}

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
		if len(tasks) > 0 {
			if err := s.AddCumulative(tasks, yacs.ConstVar(int32(res.Capacity))); err != nil {
				t.Fatal(err)
			}
		}
	}

	switch brancherMode {
	case "smallest-min":
		s.SetBrancher(yacs.NewSmallestMinBrancher(starts))
	case "alternating":
		s.SetBrancher(yacs.NewAlternatingBrancher(
			yacs.NewSmallestMinBrancher(starts),
			yacs.NewVSIDSBrancher(opts.VariableDecay, opts.PhaseSaving),
		))
	default:
		t.Fatalf("unknown brancher mode %q", brancherMode)
	}

	status := s.Minimize(makespan, nil)
	return status, s.Solution(), starts, makespan, s.Statistics()
}

func verifyRCPSPSchedule(
	t *testing.T,
	inst *parsers.Instance,
	sol yacs.Solution,
	starts []yacs.IntVar,
	makespan yacs.IntVar,
	expectOptimalMakespan bool,
) {
	t.Helper()
	ms := int(sol.Value(makespan))
	if ms < 0 || ms > inst.Horizon {
		t.Fatalf("makespan %d out of [0, %d]", ms, inst.Horizon)
	}

	taskStarts := make([]int, len(inst.Tasks))
	maxEnd := 0
	for i, task := range inst.Tasks {
		st := int(sol.Value(starts[i]))
		end := st + task.Duration
		if st < 0 || end > ms {
			t.Fatalf("task %d [%d, %d) exceeds makespan %d", i, st, end, ms)
		}
		taskStarts[i] = st
		if end > maxEnd {
			maxEnd = end
		}
	}
	if expectOptimalMakespan && ms != maxEnd {
		t.Fatalf("makespan %d != max task completion %d", ms, maxEnd)
	}

	for i, task := range inst.Tasks {
		endI := taskStarts[i] + task.Duration
		for _, succ := range task.Successors {
			if endI > taskStarts[succ] {
				t.Fatalf("precedence violated: task %d ends %d > task %d starts %d",
					i, endI, succ, taskStarts[succ])
			}
		}
	}

	for r, res := range inst.Resources {
		for timeUnit := range ms {
			usage := 0
			for i, task := range inst.Tasks {
				if r < len(task.Demands) && taskStarts[i] <= timeUnit && timeUnit < taskStarts[i]+task.Duration {
					usage += task.Demands[r]
				}
			}
			if usage > res.Capacity {
				t.Fatalf("resource %d overloaded at t=%d: usage %d > capacity %d",
					r, timeUnit, usage, res.Capacity)
			}
		}
	}
}

// ---------------------------------------------------------------------------
// Random multi-constraint CSP generator, raw validator, oracle, and fuzzer
// ---------------------------------------------------------------------------

type cspKind uint8

const (
	cspLinearLE cspKind = iota
	cspHalfReifiedLinearLE
	cspReifiedLE
	cspReifiedEQ
	cspNotEqual
	cspAllDiff
	cspCumulative
	cspClause
	cspBoolAnd
	cspBoolOr
	cspKindCount
)

type cspLit struct {
	isBool bool
	idx    int
	kind   uint8 // 0: >=, 1: <=, 2: ==, 3: != (for bool: 0 => true, 1 => false)
	val    int32
}

type cspConstraint struct {
	kind      cspKind
	boolIdx   int
	guard     cspLit
	vars      []int
	scales    []int32
	offsets   []int32
	rhs       int32
	durations []int32
	demands   []int32
	capacity  int32
	lits      []cspLit
}

type cspSpec struct {
	numInts     int
	numBools    int
	domMax      int32
	constraints []cspConstraint
}

func runCSPCheck(t *testing.T, spec cspSpec, label string) {
	t.Helper()

	var statuses [2]yacs.Status
	for idx, useCPIP := range []bool{false, true} {
		opts := yacs.DefaultOptions
		opts.UseCPIP = useCPIP
		opts.InitialRestartConflicts = 8
		opts.RestartConflictsInc = 8
		opts.ConflictBeforeReduce = 16
		opts.ConflictBeforeReduceInc = 16

		s, intVars, boolVars := buildCSP(t, spec, opts)
		st := s.Solve()
		if st == yacs.Unknown {
			t.Fatalf("%s (useCPIP=%v): unexpected Unknown status", label, useCPIP)
		}
		statuses[idx] = st
		if st == yacs.Satisfiable {
			sol := s.Solution()
			intVals := make([]int32, spec.numInts)
			for i, v := range intVars {
				intVals[i] = sol.Value(v)
				if intVals[i] < 0 || intVals[i] > spec.domMax {
					t.Fatalf("%s (useCPIP=%v): x[%d]=%d out of [0, %d]", label, useCPIP, i, intVals[i], spec.domMax)
				}
			}
			boolVals := make([]bool, spec.numBools)
			for i, b := range boolVars {
				boolVals[i] = sol.BoolValue(b)
			}
			if !evalCSP(&spec, intVals, boolVals) {
				t.Fatalf("%s (useCPIP=%v): returned solution violates raw constraints (ints=%v bools=%v)",
					label, useCPIP, intVals, boolVals)
			}
		}
	}

	if statuses[0] != statuses[1] {
		t.Fatalf("%s: 1UIP vs CPIP disagreement: 1UIP=%s CPIP=%s", label, statuses[0], statuses[1])
	}

	// Cross-check against exact brute-force oracle when the Cartesian product is tiny.
	if totalStates := cspStateSpace(spec); totalStates <= 4096 {
		oracleSAT := bruteForceCSP(&spec)
		want := yacs.Unsatisfiable
		if oracleSAT {
			want = yacs.Satisfiable
		}
		if statuses[0] != want {
			t.Fatalf("%s: solver=%s, brute-force oracle=%s", label, statuses[0], want)
		}
	}
}

func decodeCSP(data []byte) (cspSpec, bool) {
	if len(data) < 6 {
		return cspSpec{}, false
	}
	pos := 0
	nextByte := func() byte {
		b := data[pos%len(data)]
		pos++
		return b
	}

	numInts := 2 + int(nextByte()%4)  // 2..5
	numBools := 1 + int(nextByte()%3) // 1..3
	domMax := int32(1 + nextByte()%3) // 1..3
	numCons := 1 + int(nextByte()%8)  // 1..8

	readLit := func() cspLit {
		tag := nextByte()
		valByte := nextByte()
		if tag&1 == 0 {
			return cspLit{
				isBool: true,
				idx:    int(tag>>1) % numBools,
				kind:   valByte & 1,
			}
		}
		return cspLit{
			isBool: false,
			idx:    int(tag>>1) % numInts,
			kind:   (valByte >> 2) & 3,
			val:    int32(valByte % byte(domMax+1)),
		}
	}

	constraints := make([]cspConstraint, 0, numCons)
	for range numCons {
		if pos >= len(data) {
			break
		}
		kind := cspKind(nextByte() % byte(cspKindCount))
		var c cspConstraint
		c.kind = kind

		switch kind {
		case cspLinearLE, cspHalfReifiedLinearLE:
			if kind == cspHalfReifiedLinearLE {
				c.guard = readLit()
			}
			k := 2 + int(nextByte()%3)
			c.vars = make([]int, k)
			c.scales = make([]int32, k)
			c.offsets = make([]int32, k)
			for j := range k {
				c.vars[j] = int(nextByte()) % numInts
				sc := int32(nextByte()%5) - 2 // -2..2
				if sc == 0 {
					sc = 1
				}
				c.scales[j] = sc
				c.offsets[j] = int32(nextByte()%3) - 1
			}
			c.rhs = int32(nextByte()%13) - 4

		case cspReifiedLE, cspReifiedEQ:
			c.boolIdx = int(nextByte()) % numBools
			c.vars = []int{int(nextByte()) % numInts, int(nextByte()) % numInts}
			c.scales = []int32{1, 1}
			if nextByte()&1 == 1 {
				c.scales[0] = -1
			}
			c.rhs = int32(nextByte()%5) - 2 // offset

		case cspNotEqual:
			c.vars = []int{int(nextByte()) % numInts, int(nextByte()) % numInts}
			c.offsets = []int32{0, int32(nextByte()%3) - 1}

		case cspAllDiff:
			k := 2 + int(nextByte()%byte(numInts))
			if k > numInts {
				k = numInts
			}
			used := make([]bool, numInts)
			for len(c.vars) < k {
				idx := int(nextByte()) % numInts
				for used[idx] {
					idx = (idx + 1) % numInts
				}
				used[idx] = true
				c.vars = append(c.vars, idx)
			}

		case cspCumulative:
			k := 2 + int(nextByte()%3)
			c.vars = make([]int, k)
			c.durations = make([]int32, k)
			c.demands = make([]int32, k)
			for j := range k {
				c.vars[j] = int(nextByte()) % numInts
				c.durations[j] = int32(1 + nextByte()%3)
				c.demands[j] = int32(1 + nextByte()%3)
			}
			c.capacity = int32(1 + nextByte()%5)

		case cspClause:
			k := 2 + int(nextByte()%3)
			c.lits = make([]cspLit, k)
			for j := range k {
				c.lits[j] = readLit()
			}

		case cspBoolAnd, cspBoolOr:
			c.boolIdx = int(nextByte()) % numBools
			k := 1 + int(nextByte()%3)
			c.lits = make([]cspLit, k)
			for j := range k {
				c.lits[j] = readLit()
			}
		}
		constraints = append(constraints, c)
	}

	if len(constraints) == 0 {
		return cspSpec{}, false
	}
	return cspSpec{
		numInts:     numInts,
		numBools:    numBools,
		domMax:      domMax,
		constraints: constraints,
	}, true
}

func buildCSP(t *testing.T, spec cspSpec, opts yacs.Options) (*yacs.Solver, []yacs.IntVar, []yacs.BoolVar) {
	t.Helper()
	s := yacs.NewSolver(opts)
	ints := make([]yacs.IntVar, spec.numInts)
	for i := range ints {
		ints[i] = s.NewIntVar(0, spec.domMax)
	}
	bools := make([]yacs.BoolVar, spec.numBools)
	for i := range bools {
		bools[i] = s.NewBoolVar()
	}

	toPred := func(lit cspLit) yacs.Predicate {
		if lit.isBool {
			if lit.kind == 0 {
				return bools[lit.idx].True()
			}
			return bools[lit.idx].False()
		}
		v := ints[lit.idx]
		switch lit.kind {
		case 0:
			return v.GE(lit.val)
		case 1:
			return v.LE(lit.val)
		case 2:
			return v.EQ(lit.val)
		default:
			return v.NE(lit.val)
		}
	}

	for i := range spec.constraints {
		c := &spec.constraints[i]
		var err error
		switch c.kind {
		case cspLinearLE, cspHalfReifiedLinearLE:
			terms := make([]yacs.IntVar, len(c.vars))
			for j, idx := range c.vars {
				terms[j] = ints[idx].ScaleBy(c.scales[j]).OffsetBy(c.offsets[j])
			}
			if c.kind == cspLinearLE {
				err = s.AddLinearLE(terms, c.rhs)
			} else {
				err = s.AddHalfReifiedLinearLE(toPred(c.guard), terms, c.rhs)
			}

		case cspReifiedLE:
			err = s.AddReifiedLE(bools[c.boolIdx], ints[c.vars[0]].ScaleBy(c.scales[0]), ints[c.vars[1]], c.rhs)

		case cspReifiedEQ:
			err = s.AddReifiedEQ(bools[c.boolIdx], ints[c.vars[0]].ScaleBy(c.scales[0]), ints[c.vars[1]], c.rhs)

		case cspNotEqual:
			err = s.AddNotEqual(ints[c.vars[0]].OffsetBy(c.offsets[0]), ints[c.vars[1]].OffsetBy(c.offsets[1]))

		case cspAllDiff:
			vs := make([]yacs.IntVar, len(c.vars))
			for j, idx := range c.vars {
				vs[j] = ints[idx]
			}
			err = s.AddAllDiff(vs)

		case cspCumulative:
			tasks := make([]yacs.Task, len(c.vars))
			for j, idx := range c.vars {
				tasks[j] = yacs.Task{
					Start:    ints[idx],
					Duration: c.durations[j],
					Demand:   yacs.ConstVar(c.demands[j]),
				}
			}
			err = s.AddCumulative(tasks, yacs.ConstVar(c.capacity))

		case cspClause:
			lits := make([]yacs.Predicate, len(c.lits))
			for j, lit := range c.lits {
				lits[j] = toPred(lit)
			}
			s.AddClause(lits...)

		case cspBoolAnd:
			lits := make([]yacs.Predicate, len(c.lits))
			for j, lit := range c.lits {
				lits[j] = toPred(lit)
			}
			s.AddBoolAnd(bools[c.boolIdx], lits...)

		case cspBoolOr:
			lits := make([]yacs.Predicate, len(c.lits))
			for j, lit := range c.lits {
				lits[j] = toPred(lit)
			}
			s.AddBoolOr(bools[c.boolIdx], lits...)
		}
		if err != nil {
			t.Fatalf("add constraint kind=%d failed: %v", c.kind, err)
		}
	}
	return s, ints, bools
}

func evalCSP(spec *cspSpec, ints []int32, bools []bool) bool {
	evalLit := func(lit cspLit) bool {
		if lit.isBool {
			if lit.kind == 0 {
				return bools[lit.idx]
			}
			return !bools[lit.idx]
		}
		v := ints[lit.idx]
		switch lit.kind {
		case 0:
			return v >= lit.val
		case 1:
			return v <= lit.val
		case 2:
			return v == lit.val
		default:
			return v != lit.val
		}
	}

	for i := range spec.constraints {
		c := &spec.constraints[i]
		switch c.kind {
		case cspLinearLE, cspHalfReifiedLinearLE:
			if c.kind == cspHalfReifiedLinearLE && !evalLit(c.guard) {
				continue
			}
			var sum int64
			for j, idx := range c.vars {
				sum += int64(c.scales[j])*int64(ints[idx]) + int64(c.offsets[j])
			}
			if sum > int64(c.rhs) {
				return false
			}

		case cspReifiedLE:
			lhs := int64(c.scales[0]) * int64(ints[c.vars[0]])
			rhs := int64(ints[c.vars[1]]) + int64(c.rhs)
			if bools[c.boolIdx] != (lhs <= rhs) {
				return false
			}

		case cspReifiedEQ:
			lhs := int64(c.scales[0]) * int64(ints[c.vars[0]])
			rhs := int64(ints[c.vars[1]]) + int64(c.rhs)
			if bools[c.boolIdx] != (lhs == rhs) {
				return false
			}

		case cspNotEqual:
			if ints[c.vars[0]]+c.offsets[0] == ints[c.vars[1]]+c.offsets[1] {
				return false
			}

		case cspAllDiff:
			for a := range c.vars {
				for b := a + 1; b < len(c.vars); b++ {
					if ints[c.vars[a]] == ints[c.vars[b]] {
						return false
					}
				}
			}

		case cspCumulative:
			var maxEnd int32
			for j, idx := range c.vars {
				if end := ints[idx] + c.durations[j]; end > maxEnd {
					maxEnd = end
				}
			}
			for t := int32(0); t < maxEnd; t++ {
				var usage int32
				for j, idx := range c.vars {
					if ints[idx] <= t && t < ints[idx]+c.durations[j] {
						usage += c.demands[j]
					}
				}
				if usage > c.capacity {
					return false
				}
			}

		case cspClause:
			sat := false
			for _, lit := range c.lits {
				if evalLit(lit) {
					sat = true
					break
				}
			}
			if !sat {
				return false
			}

		case cspBoolAnd:
			allTrue := true
			for _, lit := range c.lits {
				if !evalLit(lit) {
					allTrue = false
					break
				}
			}
			if bools[c.boolIdx] != allTrue {
				return false
			}

		case cspBoolOr:
			anyTrue := false
			for _, lit := range c.lits {
				if evalLit(lit) {
					anyTrue = true
					break
				}
			}
			if bools[c.boolIdx] != anyTrue {
				return false
			}
		}
	}
	return true
}

func cspStateSpace(spec cspSpec) int {
	states := 1
	domSize := int(spec.domMax) + 1
	for range spec.numInts {
		states *= domSize
		if states > 1_000_000 {
			return states
		}
	}
	for range spec.numBools {
		states *= 2
		if states > 1_000_000 {
			return states
		}
	}
	return states
}

func bruteForceCSP(spec *cspSpec) bool {
	ints := make([]int32, spec.numInts)
	bools := make([]bool, spec.numBools)

	var dfsBools func(idx int) bool
	dfsBools = func(idx int) bool {
		if idx == spec.numBools {
			return evalCSP(spec, ints, bools)
		}
		bools[idx] = false
		if dfsBools(idx + 1) {
			return true
		}
		bools[idx] = true
		return dfsBools(idx + 1)
	}

	var dfsInts func(idx int) bool
	dfsInts = func(idx int) bool {
		if idx == spec.numInts {
			return dfsBools(0)
		}
		for v := int32(0); v <= spec.domMax; v++ {
			ints[idx] = v
			if dfsInts(idx + 1) {
				return true
			}
		}
		return false
	}
	return dfsInts(0)
}

func deterministicBytes(seed uint64, n int) []byte {
	out := make([]byte, n)
	x := seed
	for i := range n {
		x ^= x << 13
		x ^= x >> 7
		x ^= x << 17
		out[i] = byte(x)
	}
	return out
}
