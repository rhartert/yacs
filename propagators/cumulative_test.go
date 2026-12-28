package propagators

import (
	"math/rand"
	"testing"

	"github.com/rhartert/yacs/engine"
)

func TestTimeTableGHSDirectFilteringAndEdgeCases(t *testing.T) {
	t.Run("negative duration returns Init error", func(t *testing.T) {
		s := engine.NewSolver()
		x := s.NewIntVar(0, 5)
		err := s.AddPropagator(NewTimeTableGHS([]Task{
			{Start: x, Duration: -1, Demand: engine.ConstVar(1)},
		}, engine.ConstVar(2)))
		if err == nil {
			t.Fatal("expected error for negative task duration, got nil")
		}
	})

	t.Run("big-step left-to-right and right-to-left jumps across wide mandatory part", func(t *testing.T) {
		build := func() (*engine.Solver, engine.IntVar, engine.IntVar) {
			s := engine.NewSolver()
			s0 := s.NewIntVar(1, 1)
			s1 := s.NewIntVar(0, 12)
			s2 := s.NewIntVar(-4, 8)
			tasks := []Task{
				{Start: s0, Duration: 9, Demand: engine.ConstVar(3)},
				{Start: s1, Duration: 3, Demand: engine.ConstVar(2)},
				{Start: s2, Duration: 3, Demand: engine.ConstVar(2)},
			}
			if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(4))); err != nil {
				t.Fatal(err)
			}
			return s, s1, s2
		}

		// Both bounds must be deduced purely at root propagation!
		s, s1, s2 := build()
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{s1.LE(9)}); st != engine.Unsatisfiable {
			t.Fatalf("s1<=9 status=%v, want Unsatisfiable", st)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{s2.GE(-1)}); st != engine.Unsatisfiable {
			t.Fatalf("s2>=-1 status=%v, want Unsatisfiable", st)
		}
		if st := s.Minimize(s1, nil); st != engine.Satisfiable || s.Value(s1) != 10 {
			t.Fatalf("min(s1) = (%v, %d), want (Satisfiable, 10)", st, s.Value(s1))
		}

		sMax, _, s2Max := build()
		if st := sMax.Maximize(s2Max, nil); st != engine.Satisfiable || sMax.Value(s2Max) != -2 {
			t.Fatalf("max(s2) = (%v, %d), want (Satisfiable, -2)", st, sMax.Value(s2Max))
		}
	})

	t.Run("many mandatory parts (>16 events) and non-unit scale starts", func(t *testing.T) {
		s := engine.NewSolver()
		tasks := make([]Task, 0, 11)
		// 10 fixed tasks at [0,2), [2,4), ..., [18,20) each with demand 3 (cap = 4) => 20 sweep events!
		for i := range 10 {
			st := s.NewIntVar(int32(2*i), int32(2*i))
			tasks = append(tasks, Task{Start: st, Duration: 2, Demand: engine.ConstVar(3)})
		}
		// Task 10 has Start = 2*u (even starts in [0, 24]), dur=2, dem=2 -> must jump past [0, 20) to >= 20 (u >= 10)!
		u := s.NewIntVar(0, 12)
		tasks = append(tasks, Task{Start: u.ScaleBy(2), Duration: 2, Demand: engine.ConstVar(2)})
		if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(4))); err != nil {
			t.Fatal(err)
		}
		if st := s.Minimize(u, nil); st != engine.Satisfiable || s.Value(u) != 10 {
			t.Fatalf("min(u) = (%v, %d), want (Satisfiable, 10)", st, s.Value(u))
		}
	})

	t.Run("peak capacity tightening and mandatory-part overload conflict", func(t *testing.T) {
		// Two tasks with overlapping mandatory parts [2, 4) of demands 2 and 3 => peak = 5.
		s := engine.NewSolver()
		t0 := s.NewIntVar(1, 2) // dur 4 => MP [2, 5)
		t1 := s.NewIntVar(2, 2) // dur 2 => MP [2, 4)
		capVar := s.NewIntVar(0, 10)
		tasks := []Task{
			{Start: t0, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: t1, Duration: 2, Demand: engine.ConstVar(3)},
		}
		if err := s.AddPropagator(NewTimeTableGHS(tasks, capVar)); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{capVar.LE(4)}); st != engine.Unsatisfiable {
			t.Fatalf("cap<=4 with peak 5 status=%v, want Unsatisfiable", st)
		}
		if st := s.Minimize(capVar, nil); st != engine.Satisfiable || s.Value(capVar) != 5 {
			t.Fatalf("min(cap) = (%v, %d), want (Satisfiable, 5)", st, s.Value(capVar))
		}

		// Direct overload conflict at root when cap <= 4.
		sUnsat := engine.NewSolver()
		u0 := sUnsat.NewIntVar(1, 2)
		u1 := sUnsat.NewIntVar(2, 2)
		if err := sUnsat.AddPropagator(NewTimeTableGHS([]Task{
			{Start: u0, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: u1, Duration: 2, Demand: engine.ConstVar(3)},
		}, engine.ConstVar(4))); err != nil {
			t.Fatal(err)
		}
		if st := sUnsat.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("overload status=%v, want Unsatisfiable", st)
		}
		if dec := sUnsat.Statistics().Decisions; dec != 0 {
			t.Fatalf("root overload decisions=%d, want 0", dec)
		}
	})

	t.Run("zero duration and zero demand tasks are inert", func(t *testing.T) {
		s := engine.NewSolver()
		s0 := s.NewIntVar(0, 2)
		s1 := s.NewIntVar(0, 2)
		s2 := s.NewIntVar(0, 2)
		tasks := []Task{
			{Start: s0, Duration: 0, Demand: engine.ConstVar(100)}, // zero duration
			{Start: s1, Duration: 5, Demand: engine.ConstVar(0)},   // zero demand
			{Start: s2, Duration: 2, Demand: engine.ConstVar(3)},   // fits in cap=3
		}
		if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(3))); err != nil {
			t.Fatal(err)
		}
		got := 0
		st := s.SolveAll([]engine.IntVar{s0, s1, s2}, func(engine.Solution) bool {
			got++
			return true
		})
		if st != engine.Satisfiable || got != 27 {
			t.Fatalf("status=%v got=%d, want Satisfiable 27", st, got)
		}
	})

	t.Run("negative capacity rejected", func(t *testing.T) {
		s := engine.NewSolver()
		capVar := s.NewIntVar(-3, -1)
		if err := s.AddPropagator(NewTimeTableGHS(nil, capVar)); err != nil {
			t.Fatal(err)
		}
		if st := s.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("negative capacity status=%v, want Unsatisfiable", st)
		}
	})
}

func checkCumulativeSchedule(starts, durs, dems []int32, capVal int32) bool {
	if capVal < 0 {
		return false
	}
	// Check every start time point where usage can jump (sufficient for step functions).
	for i := range starts {
		if durs[i] == 0 || dems[i] == 0 {
			continue
		}
		t := starts[i]
		var usage int64
		for j := range starts {
			if durs[j] > 0 && starts[j] <= t && t < starts[j]+durs[j] {
				usage += int64(dems[j])
			}
		}
		if usage > int64(capVal) {
			return false
		}
	}
	return true
}

func TestTimeTableGHSBruteForceOracleConstantDemands(t *testing.T) {
	rng := rand.New(rand.NewSource(404))

	for trial := range 25 {
		nTasks := 4
		lbs := make([]int32, nTasks)
		ubs := make([]int32, nTasks)
		durs := make([]int32, nTasks)
		dems := make([]int32, nTasks)
		negStart := make([]bool, nTasks)
		for i := range nTasks {
			lbs[i] = int32(rng.Intn(3))
			ubs[i] = lbs[i] + int32(rng.Intn(4)+1)
			durs[i] = int32(rng.Intn(4)) // includes 0-duration tasks
			dems[i] = int32(rng.Intn(4)) // includes 0-demand tasks
			negStart[i] = rng.Intn(4) == 0
		}
		capVal := int32(1 + rng.Intn(5))

		want := 0
		starts := make([]int32, nTasks)
		var dfs func(idx int)
		dfs = func(idx int) {
			if idx == nTasks {
				if checkCumulativeSchedule(starts, durs, dems, capVal) {
					want++
				}
				return
			}
			for v := lbs[idx]; v <= ubs[idx]; v++ {
				starts[idx] = v
				dfs(idx + 1)
			}
		}
		dfs(0)

		for _, useCPIP := range []bool{false, true} {
			opts := engine.DefaultOptions
			opts.UseCPIP = useCPIP
			s := engine.NewSolver(opts)
			startViews := make([]engine.IntVar, nTasks)
			tasks := make([]Task, nTasks)
			for i := range nTasks {
				if negStart[i] {
					// Underlying variable u in [-ubs, -lbs], Start = -u in [lbs, ubs].
					u := s.NewIntVar(-ubs[i], -lbs[i])
					startViews[i] = u.Negate()
				} else {
					startViews[i] = s.NewIntVar(lbs[i], ubs[i])
				}
				tasks[i] = Task{
					Start:    startViews[i],
					Duration: durs[i],
					Demand:   engine.ConstVar(dems[i]),
				}
			}

			if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(capVal))); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}

			got := 0
			gotStarts := make([]int32, nTasks)
			st := s.SolveAll(startViews, func(sol engine.Solution) bool {
				for i := range nTasks {
					gotStarts[i] = sol.Value(startViews[i])
				}
				if !checkCumulativeSchedule(gotStarts, durs, dems, capVal) {
					t.Errorf("trial %d (useCPIP=%v): invalid schedule starts=%v durs=%v dems=%v cap=%d",
						trial, useCPIP, gotStarts, durs, dems, capVal)
				}
				got++
				return true
			})
			if want == 0 {
				if st != engine.Unsatisfiable {
					t.Fatalf("trial %d (useCPIP=%v): status=%v, want Unsatisfiable", trial, useCPIP, st)
				}
			} else if st != engine.Satisfiable || got != want {
				t.Fatalf("trial %d (useCPIP=%v): status=%v got=%d want=%d", trial, useCPIP, st, got, want)
			}
		}
	}
}

func TestTimeTableGHSVariableDemandsAndCapacityOracle(t *testing.T) {
	rng := rand.New(rand.NewSource(505))

	for trial := range 15 {
		const nTasks = 3
		sLB := make([]int32, nTasks)
		sUB := make([]int32, nTasks)
		durs := make([]int32, nTasks)
		dLB := make([]int32, nTasks)
		dUB := make([]int32, nTasks)
		for i := range nTasks {
			sLB[i] = int32(rng.Intn(2))
			sUB[i] = sLB[i] + int32(rng.Intn(3)+1)
			durs[i] = int32(1 + rng.Intn(3))
			dLB[i] = int32(rng.Intn(2)) // can include 0
			dUB[i] = dLB[i] + int32(rng.Intn(2)+1)
		}
		capLB := int32(1 + rng.Intn(2))
		capUB := capLB + int32(rng.Intn(3)+1)

		want := 0
		starts := make([]int32, nTasks)
		dems := make([]int32, nTasks)
		var dfs func(idx int)
		dfs = func(idx int) {
			if idx == nTasks {
				for c := capLB; c <= capUB; c++ {
					if checkCumulativeSchedule(starts, durs, dems, c) {
						want++
					}
				}
				return
			}
			for sv := sLB[idx]; sv <= sUB[idx]; sv++ {
				starts[idx] = sv
				for dv := dLB[idx]; dv <= dUB[idx]; dv++ {
					dems[idx] = dv
					dfs(idx + 1)
				}
			}
		}
		dfs(0)

		for _, useCPIP := range []bool{false, true} {
			opts := engine.DefaultOptions
			opts.UseCPIP = useCPIP
			s := engine.NewSolver(opts)

			allVars := make([]engine.IntVar, 0, 2*nTasks+1)
			startVars := make([]engine.IntVar, nTasks)
			demVars := make([]engine.IntVar, nTasks)
			tasks := make([]Task, nTasks)
			for i := range nTasks {
				startVars[i] = s.NewIntVar(sLB[i], sUB[i])
				if i == 0 {
					// Exercise negative-scale demand view.
					u := s.NewIntVar(-dUB[i], -dLB[i])
					demVars[i] = u.Negate()
				} else {
					demVars[i] = s.NewIntVar(dLB[i], dUB[i])
				}
				tasks[i] = Task{Start: startVars[i], Duration: durs[i], Demand: demVars[i]}
				allVars = append(allVars, startVars[i], demVars[i])
			}
			// Exercise negative-scale capacity view on odd trials.
			var capVar engine.IntVar
			if trial%2 == 1 {
				uCap := s.NewIntVar(-capUB, -capLB)
				capVar = uCap.Negate()
			} else {
				capVar = s.NewIntVar(capLB, capUB)
			}
			allVars = append(allVars, capVar)

			if err := s.AddPropagator(NewTimeTableGHS(tasks, capVar)); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}

			got := 0
			gotStarts := make([]int32, nTasks)
			gotDems := make([]int32, nTasks)
			st := s.SolveAll(allVars, func(sol engine.Solution) bool {
				for i := range nTasks {
					gotStarts[i] = sol.Value(startVars[i])
					gotDems[i] = sol.Value(demVars[i])
				}
				if !checkCumulativeSchedule(gotStarts, durs, gotDems, sol.Value(capVar)) {
					t.Errorf("trial %d (useCPIP=%v): invalid variable-demand schedule", trial, useCPIP)
				}
				got++
				return true
			})
			if want == 0 {
				if st != engine.Unsatisfiable {
					t.Fatalf("trial %d (useCPIP=%v): status=%v, want Unsatisfiable", trial, useCPIP, st)
				}
			} else if st != engine.Satisfiable || got != want {
				t.Fatalf("trial %d (useCPIP=%v): status=%v got=%d want=%d", trial, useCPIP, st, got, want)
			}
		}
	}
}

func TestTimeTableGHSMiniRCPSPOptimum(t *testing.T) {
	// 5 tasks with precedence edges + cumulative resource (cap = 4):
	// T0: dur 3, dem 2
	// T1: dur 2, dem 3
	// T2: dur 4, dem 2 (after T0)
	// T3: dur 2, dem 2 (after T1)
	// T4: dur 3, dem 2 (after T0, T1)
	// Minimize makespan = max_i (start_i + dur_i).
	durs := []int32{3, 2, 4, 2, 3}
	dems := []int32{2, 3, 2, 2, 2}
	const capVal = int32(4)

	for _, useCPIP := range []bool{false, true} {
		opts := engine.DefaultOptions
		opts.UseCPIP = useCPIP
		s := engine.NewSolver(opts)
		starts := make([]engine.IntVar, len(durs))
		tasks := make([]Task, len(durs))
		for i := range durs {
			starts[i] = s.NewIntVar(0, 15)
			tasks[i] = Task{Start: starts[i], Duration: durs[i], Demand: engine.ConstVar(dems[i])}
		}
		makespan := s.NewIntVar(0, 20)

		// Precedences: s0 + 3 <= s2, s1 + 2 <= s3, s0 + 3 <= s4, s1 + 2 <= s4.
		precedences := [][2]int{{0, 2}, {1, 3}, {0, 4}, {1, 4}}
		for _, e := range precedences {
			u, v := e[0], e[1]
			if err := s.AddPropagator(NewLinearLE([]engine.IntVar{starts[u], starts[v].Negate()}, -durs[u])); err != nil {
				t.Fatal(err)
			}
		}
		for i := range durs {
			if err := s.AddPropagator(NewLinearLE([]engine.IntVar{starts[i], makespan.Negate()}, -durs[i])); err != nil {
				t.Fatal(err)
			}
		}
		if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(capVal))); err != nil {
			t.Fatal(err)
		}

		st := s.Minimize(makespan, nil)
		if st != engine.Satisfiable {
			t.Fatalf("useCPIP=%v RCPSP status=%v, want Satisfiable", useCPIP, st)
		}
		sol := s.Solution()
		gotStarts := make([]int32, len(durs))
		for i := range durs {
			gotStarts[i] = sol.Value(starts[i])
		}
		if !checkCumulativeSchedule(gotStarts, durs, dems, capVal) {
			t.Fatalf("useCPIP=%v invalid cumulative schedule: %v", useCPIP, gotStarts)
		}
		for _, e := range precedences {
			if gotStarts[e[0]]+durs[e[0]] > gotStarts[e[1]] {
				t.Fatalf("useCPIP=%v violated precedence %v: %v", useCPIP, e, gotStarts)
			}
		}
		// Optimal makespan is 9: T1 (dem 3) cannot overlap T0 or T2 (each dem 2, cap 4),
		// and T0 precedes T2, so T0, T1, T2 require at least 3 + 2 + 4 = 9 time units
		// (achieved by T1=[0,2), T0=[2,5), T3=[2,4), T2=[5,9), T4=[5,8)).
		if got := sol.Value(makespan); got != 9 {
			t.Fatalf("useCPIP=%v RCPSP makespan = %d, want 9 (starts=%v)", useCPIP, got, gotStarts)
		}
	}
}

func TestTimeTableGHSZeroAllocSort(t *testing.T) {
	for _, n := range []int{8, 32} {
		ev := make([]sweepEvent, n)
		allocs := testing.AllocsPerRun(50, func() {
			for i := range n {
				ev[i] = sweepEvent{time: int64((i*11 + 5) % n), delta: 1}
			}
			sortSweepEvents(ev)
		})
		if allocs != 0 {
			t.Fatalf("n=%d sortSweepEvents allocated %.1f times/run, want 0", n, allocs)
		}
	}
}

func TestTimeTableGHSWideMandatoryPartSingleStepJump(t *testing.T) {
	// Task A occupies [0, 500_000_000) mandatorily (demand 2, cap 2).
	// Task B has duration 1 over [0, 500_000_000] (demand 1): must jump in O(1)
	// directly to 500_000_000 (LB pass), and symmetrically for Task C over
	// [-1, 499_999_999] must jump in O(1) directly to -1 (UB pass).
	const wide int32 = 500_000_000

	s := engine.NewSolver()
	sA := s.NewIntVar(0, 0)
	sB := s.NewIntVar(0, wide)
	sC := s.NewIntVar(-1, wide-1)

	err := s.AddPropagator(NewTimeTableGHS([]Task{
		{Start: sA, Duration: wide, Demand: engine.ConstVar(2)},
		{Start: sB, Duration: 1, Demand: engine.ConstVar(1)},
		{Start: sC, Duration: 1, Demand: engine.ConstVar(1)},
	}, engine.ConstVar(2)))
	if err != nil {
		t.Fatal(err)
	}
	if st := s.Solve(); st != engine.Satisfiable {
		t.Fatalf("wide single-step jump solve = %v, want Satisfiable", st)
	}
	if s.Value(sB) != wide {
		t.Fatalf("sB = %d, want %d", s.Value(sB), wide)
	}
	if s.Value(sC) != -1 {
		t.Fatalf("sC = %d, want -1", s.Value(sC))
	}
	// Verify O(1) propagations rather than O(wide) steps.
	if props := s.Statistics().Propagations; props > 20 {
		t.Fatalf("expected O(1) propagations for wide rectangle jump, got %d", props)
	}
}

func TestTimeTableGHSSingleTaskDemandAndScaledVars(t *testing.T) {
	// 1. Single-task demand overload without any mandatory part -> root UNSAT with 0 decisions.
	s1 := engine.NewSolver()
	st1 := s1.NewIntVar(0, engine.MaxVal)
	if err := s1.AddPropagator(NewTimeTableGHS([]Task{
		{Start: st1, Duration: 1, Demand: engine.ConstVar(5)},
	}, engine.ConstVar(3))); err != nil {
		t.Fatal(err)
	}
	if st := s1.Solve(); st != engine.Unsatisfiable {
		t.Fatalf("single-task overload status = %v, want Unsatisfiable", st)
	}
	if d := s1.Statistics().Decisions; d != 0 {
		t.Fatalf("expected 0 decisions on root single-task overload, got %d", d)
	}

	// 2. Single-task demand tightens lb(capacity) >= dem without any mandatory part.
	s2 := engine.NewSolver()
	st2 := s2.NewIntVar(0, engine.MaxVal)
	cap2 := s2.NewIntVar(0, 10)
	if err := s2.AddPropagator(NewTimeTableGHS([]Task{
		{Start: st2, Duration: 1, Demand: engine.ConstVar(6)},
	}, cap2)); err != nil {
		t.Fatal(err)
	}
	if st := s2.Minimize(cap2, nil); st != engine.Satisfiable || s2.Value(cap2) != 6 {
		t.Fatalf("no-MP capacity tightening: status=%v cap=%d, want SAT 6", st, s2.Value(cap2))
	}

	// 3. Variable Demand and Capacity with |Scale| > 1 checked against brute-force oracle.
	for _, useCPIP := range []bool{false, true} {
		opts := engine.DefaultOptions
		opts.UseCPIP = useCPIP
		s := engine.NewSolver(opts)
		t0 := s.NewIntVar(0, 2)
		t1 := s.NewIntVar(0, 2)
		d0Raw := s.NewIntVar(1, 2) // Demand = 2*d0Raw in {2, 4}
		cRaw := s.NewIntVar(1, 3)  // Capacity = 2*cRaw in {2, 4, 6}
		tasks := []Task{
			{Start: t0, Duration: 2, Demand: d0Raw.ScaleBy(2)},
			{Start: t1, Duration: 2, Demand: engine.ConstVar(2)},
		}
		if err := s.AddPropagator(NewTimeTableGHS(tasks, cRaw.ScaleBy(2))); err != nil {
			t.Fatal(err)
		}

		// Brute-force count over (t0, t1, d0Raw, cRaw).
		wantCount := 0
		for v0 := int32(0); v0 <= 2; v0++ {
			for v1 := int32(0); v1 <= 2; v1++ {
				for vd := int32(1); vd <= 2; vd++ {
					for vc := int32(1); vc <= 3; vc++ {
						if checkCumulativeSchedule([]int32{v0, v1}, []int32{2, 2}, []int32{2 * vd, 2}, 2*vc) {
							wantCount++
						}
					}
				}
			}
		}

		gotCount := 0
		vars := []engine.IntVar{t0, t1, d0Raw, cRaw}
		s.SolveAll(vars, func(sol engine.Solution) bool {
			gotCount++
			if !checkCumulativeSchedule(
				[]int32{sol.Value(t0), sol.Value(t1)},
				[]int32{2, 2},
				[]int32{2 * sol.Value(d0Raw), 2},
				2*sol.Value(cRaw),
			) {
				t.Fatalf("useCPIP=%v invalid scaled cumulative solution", useCPIP)
			}
			return true
		})
		if gotCount != wantCount {
			t.Fatalf("useCPIP=%v scaled demand/cap count = %d, want %d", useCPIP, gotCount, wantCount)
		}
	}
}
