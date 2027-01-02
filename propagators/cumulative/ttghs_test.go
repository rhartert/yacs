package cumulative

import (
	"fmt"
	"math/rand"
	"slices"
	"testing"
	"unsafe"

	"github.com/rhartert/yacs/engine"
	"github.com/rhartert/yacs/propagators"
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
			if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[u], starts[v].Negate()}, -durs[u])); err != nil {
				t.Fatal(err)
			}
		}
		for i := range durs {
			if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[i], makespan.Negate()}, -durs[i])); err != nil {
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
		items := make([]taskTime, n)
		allocs := testing.AllocsPerRun(50, func() {
			for i := range n {
				items[i] = taskTime{time: int64((i*11 + 5) % n), task: int32(i)}
			}
			incrementalSortAsc(items)
		})
		if allocs != 0 {
			t.Fatalf("n=%d incrementalSortAsc allocated %.1f times/run, want 0", n, allocs)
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

// ---------------------------------------------------------------------------
// Correctness verification harness: shadow profile + eager reason soundness
// ---------------------------------------------------------------------------

type refRect struct {
	start  int64
	end    int64
	height int64
}

func referenceBuildProfile(p *TimeTableGHS, ctx *engine.PropagationContext) (rects []refRect, maxHeight, peakTime int64) {
	type ev struct {
		time  int64
		delta int64
	}
	var evs []ev
	for _, task := range p.prof.tasks {
		est := int64(ctx.LowerBound(task.Start))
		lst := int64(ctx.UpperBound(task.Start))
		earliestEnd := est + int64(task.Duration)
		dem := int64(ctx.LowerBound(task.Demand))
		if dem > 0 && lst < earliestEnd {
			evs = append(evs, ev{time: lst, delta: dem}, ev{time: earliestEnd, delta: -dem})
		}
	}
	if len(evs) == 0 {
		return nil, 0, 0
	}
	slices.SortFunc(evs, func(a, b ev) int {
		if a.time < b.time {
			return -1
		}
		if a.time > b.time {
			return 1
		}
		return 0
	})
	var h int64
	for i := 0; i < len(evs); {
		t := evs[i].time
		for i < len(evs) && evs[i].time == t {
			h += evs[i].delta
			i++
		}
		if i < len(evs) && h > 0 {
			rects = append(rects, refRect{start: t, end: evs[i].time, height: h})
			if h > maxHeight {
				maxHeight = h
				peakTime = t
			}
		}
	}
	return rects, maxHeight, peakTime
}

func extractGotProfileRects(p *TimeTableGHS) []refRect {
	segs := p.prof.segs
	if len(segs) < 3 {
		return nil
	}
	out := make([]refRect, 0, len(segs))
	for k := 1; k < len(segs)-2; k++ {
		if segs[k].height > 0 {
			out = append(out, refRect{
				start:  segs[k].start,
				end:    segs[k+1].start,
				height: segs[k].height,
			})
		}
	}
	return out
}

func attachTimeTableVerifier(t *testing.T, p *TimeTableGHS) {
	t.Helper()
	p.debug = &ttDebug{
		checkProfile: func(p *TimeTableGHS, ctx *engine.PropagationContext, maxHeight, peakTime int64) {
			wantRects, wantMax, _ := referenceBuildProfile(p, ctx)
			gotRects := extractGotProfileRects(p)
			ubCap := int64(ctx.UpperBound(p.prof.capacity))

			if wantMax > ubCap {
				// Early overload abort is valid as long as maxHeight > ubCap and
				// peakTime is genuinely overloaded under the reference profile.
				if maxHeight <= ubCap {
					t.Fatalf("reference overloaded (max=%d > ubCap=%d), got maxHeight=%d", wantMax, ubCap, maxHeight)
				}
				var peakUsage int64
				for _, r := range wantRects {
					if r.start <= peakTime && peakTime < r.end {
						peakUsage = r.height
						break
					}
				}
				if peakUsage <= ubCap {
					t.Fatalf("early overload peakTime=%d has ref usage=%d <= ubCap=%d", peakTime, peakUsage, ubCap)
				}
				return
			}

			// Semantic profile equivalence: gotRects must match wantRects height at
			// every boundary and must not span strictly across any want MP boundary
			// (harmless equal-height splits are permitted after shallow undo).
			for _, g := range gotRects {
				var wh int64
				for _, w := range wantRects {
					if w.start <= g.start && g.start < w.end {
						wh = w.height
						break
					}
				}
				if g.height != wh {
					t.Fatalf("profile height mismatch at [%d,%d): got=%d want=%d\ngot:  %v\nwant: %v",
						g.start, g.end, g.height, wh, gotRects, wantRects)
				}
				for _, w := range wantRects {
					if g.start < w.start && w.start < g.end {
						t.Fatalf("profile segment [%d,%d) crosses want boundary %d\ngot:  %v\nwant: %v",
							g.start, g.end, w.start, gotRects, wantRects)
					}
					if g.start < w.end && w.end < g.end {
						t.Fatalf("profile segment [%d,%d) crosses want boundary %d\ngot:  %v\nwant: %v",
							g.start, g.end, w.end, gotRects, wantRects)
					}
				}
			}
			for _, w := range wantRects {
				var gh int64
				for _, g := range gotRects {
					if g.start <= w.start && w.start < g.end {
						gh = g.height
						break
					}
				}
				if gh != w.height {
					t.Fatalf("profile missing/mismatched want segment [%d,%d): got=%d want=%d\ngot:  %v\nwant: %v",
						w.start, w.end, gh, w.height, gotRects, wantRects)
				}
			}
			if maxHeight != wantMax {
				t.Fatalf("maxHeight mismatch: got=%d want=%d", maxHeight, wantMax)
			}
			if wantMax > 0 {
				var peakUsage int64
				for _, r := range wantRects {
					if r.start <= peakTime && peakTime < r.end {
						peakUsage = r.height
						break
					}
				}
				if peakUsage != wantMax {
					t.Fatalf("peakTime=%d ref usage=%d != wantMax=%d", peakTime, peakUsage, wantMax)
				}
			}

			// Every currently unfixed task must still reside in the active prefixes
			// of byEST and byLCT (reversible sparse-set invariant).
			inEST := make([]bool, len(p.prof.tasks))
			for _, e := range p.prof.byEST[:p.prof.nUnfixedEST.Value()] {
				inEST[e.task] = true
			}
			inLCT := make([]bool, len(p.prof.tasks))
			for _, e := range p.byLCT[:p.nUnfixedLCT.Value()] {
				inLCT[e.task] = true
			}
			for i, task := range p.prof.tasks {
				if ctx.LowerBound(task.Start) < ctx.UpperBound(task.Start) {
					if !inEST[i] {
						t.Fatalf("unfixed task %d missing from byEST[0:%d]", i, p.prof.nUnfixedEST.Value())
					}
					if !inLCT[i] {
						t.Fatalf("unfixed task %d missing from byLCT[0:%d]", i, p.nUnfixedLCT.Value())
					}
				}
			}
		},
		checkPost: func(p *TimeTableGHS, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
			verifyReasonEntailedAndSound(t, p, ctx, pred, reason, false)
		},
		checkConflict: func(p *TimeTableGHS, ctx *engine.PropagationContext, reason []engine.Predicate) {
			verifyReasonEntailedAndSound(t, p, ctx, engine.NoPredicate, reason, true)
		},
	}
}

func applyPredToDomBounds(
	domLB, domUB map[engine.DomainID]int64,
	ctx *engine.PropagationContext,
	pred engine.Predicate,
) (empty bool) {
	if pred == engine.NoPredicate || pred.IsTrueConst() {
		return false
	}
	if pred.IsFalseConst() {
		return true
	}
	dom := pred.Domain()
	lb, ok := domLB[dom]
	if !ok {
		base := engine.NewIntVar(dom)
		lb = int64(ctx.InitLowerBound(base))
		domLB[dom] = lb
		domUB[dom] = int64(ctx.InitUpperBound(base))
	}
	ub := domUB[dom]
	v := int64(pred.Value())
	switch pred.Kind() {
	case engine.PredGE:
		if v > lb {
			lb = v
			domLB[dom] = lb
		}
	case engine.PredLE:
		if v < ub {
			ub = v
			domUB[dom] = ub
		}
	case engine.PredEQ:
		if v > lb {
			lb = v
			domLB[dom] = lb
		}
		if v < ub {
			ub = v
			domUB[dom] = ub
		}
	case engine.PredNE:
		if lb == v && ub == v {
			return true
		}
	}
	return lb > ub
}

func relaxedVarBounds(
	domLB, domUB map[engine.DomainID]int64,
	ctx *engine.PropagationContext,
	v engine.IntVar,
) (lb, ub int64) {
	if v.IsConst() {
		return int64(v.Offset), int64(v.Offset)
	}
	dlb, ok := domLB[v.ID]
	var dub int64
	if !ok {
		base := engine.NewIntVar(v.ID)
		dlb = int64(ctx.InitLowerBound(base))
		dub = int64(ctx.InitUpperBound(base))
	} else {
		dub = domUB[v.ID]
	}
	sc := int64(v.Scale)
	off := int64(v.Offset)
	if sc > 0 {
		return sc*dlb + off, sc*dub + off
	}
	return sc*dub + off, sc*dlb + off
}

// verifyReasonEntailedAndSound checks that:
//  1. Every predicate in reason is currently entailed under ctx.
//  2. Intersecting initial domains with reason (and pred.Not() for non-conflict
//     posts) provably triggers a domain wipeout, single-task demand overload,
//     negative capacity, or mandatory-part overload.
func verifyReasonEntailedAndSound(
	t *testing.T,
	p *TimeTableGHS,
	ctx *engine.PropagationContext,
	pred engine.Predicate,
	reason []engine.Predicate,
	isConflict bool,
) {
	t.Helper()
	for _, r := range reason {
		if !ctx.IsTrue(r) {
			t.Fatalf("unsound reason: predicate %s is not currently true (pred=%s conflict=%v)", r, pred, isConflict)
		}
	}
	// Posting capacity >= 0 with nil reason is unconditionally valid by constraint definition.
	if !isConflict && len(reason) == 0 && pred == varGE64(p.prof.capacity, 0) {
		return
	}

	domLB := make(map[engine.DomainID]int64, len(reason)+2)
	domUB := make(map[engine.DomainID]int64, len(reason)+2)
	for _, r := range reason {
		if applyPredToDomBounds(domLB, domUB, ctx, r) {
			return // reason itself implies domain contradiction
		}
	}
	if !isConflict {
		if applyPredToDomBounds(domLB, domUB, ctx, pred.Not()) {
			return // reason implies pred purely on its variable domain
		}
	}

	_, ubCap := relaxedVarBounds(domLB, domUB, ctx, p.prof.capacity)
	if ubCap < 0 {
		return
	}

	type mpEv struct {
		time  int64
		delta int64
	}
	checkMPOverload := func(excludeIdx int, extraCap int64) bool {
		var evs []mpEv
		for j, task := range p.prof.tasks {
			if j == excludeIdx {
				continue
			}
			demLB, _ := relaxedVarBounds(domLB, domUB, ctx, task.Demand)
			if demLB <= 0 {
				continue
			}
			est, lst := relaxedVarBounds(domLB, domUB, ctx, task.Start)
			earliestEnd := est + int64(task.Duration)
			if lst < earliestEnd {
				evs = append(evs, mpEv{time: lst, delta: demLB}, mpEv{time: earliestEnd, delta: -demLB})
			}
		}
		if len(evs) == 0 {
			return false
		}
		slices.SortFunc(evs, func(a, b mpEv) int {
			if a.time < b.time {
				return -1
			}
			if a.time > b.time {
				return 1
			}
			return 0
		})
		var h int64
		for i := 0; i < len(evs); {
			tm := evs[i].time
			for i < len(evs) && evs[i].time == tm {
				h += evs[i].delta
				i++
			}
			if h > extraCap {
				return true
			}
		}
		return false
	}

	for _, task := range p.prof.tasks {
		demLB, _ := relaxedVarBounds(domLB, domUB, ctx, task.Demand)
		if demLB > ubCap {
			return // single-task overload implied by reason (+ !pred)
		}
	}
	if checkMPOverload(-1, ubCap) {
		return // MP overload implied by reason (+ !pred)
	}

	// For a start-bound tightening [start_i >= rEnd] or [start_i <= rStart-dur],
	// negating pred restricts task i's start to [estR, lstR] where EVERY value s
	// in [estR, lstR] overlaps some overloaded segment of the other tasks'
	// relaxed MP profile (even when task i itself has no mandatory part).
	if !isConflict {
		for i, task := range p.prof.tasks {
			if task.Start.IsConst() || task.Start.ID != pred.Domain() {
				continue
			}
			demLB, _ := relaxedVarBounds(domLB, domUB, ctx, task.Demand)
			if demLB <= 0 {
				continue
			}
			estR, lstR := relaxedVarBounds(domLB, domUB, ctx, task.Start)
			dur := int64(task.Duration)
			var evs []mpEv
			for j, other := range p.prof.tasks {
				if j == i {
					continue
				}
				od, _ := relaxedVarBounds(domLB, domUB, ctx, other.Demand)
				if od <= 0 {
					continue
				}
				oe, ol := relaxedVarBounds(domLB, domUB, ctx, other.Start)
				oect := oe + int64(other.Duration)
				if ol < oect {
					evs = append(evs, mpEv{time: ol, delta: od}, mpEv{time: oect, delta: -od})
				}
			}
			slices.SortFunc(evs, func(a, b mpEv) int {
				if a.time < b.time {
					return -1
				}
				if a.time > b.time {
					return 1
				}
				return 0
			})
			// Sweep overloaded intervals [tm, nextTm) -> forbidden starts [tm-dur+1, nextTm-1].
			// Since evs is sorted, forbidden intervals appear in ascending start order.
			coveredUntil := estR - 1
			var h int64
			for k := 0; k < len(evs); {
				tm := evs[k].time
				for k < len(evs) && evs[k].time == tm {
					h += evs[k].delta
					k++
				}
				if k < len(evs) && h+demLB > ubCap {
					fStart := tm - dur + 1
					fEnd := evs[k].time - 1
					if fStart <= coveredUntil+1 && fEnd > coveredUntil {
						coveredUntil = fEnd
						if coveredUntil >= lstR {
							return
						}
					}
				}
			}
		}
	}

	t.Fatalf("unsound explanation: reason %v does not imply %s (conflict=%v, ubCap=%d, domLB=%v, domUB=%v)",
		reason, pred, isConflict, ubCap, domLB, domUB)
}

func TestTimeTableGHSSharedStartsAndViewsVerified(t *testing.T) {
	rng := rand.New(rand.NewSource(707))
	for trial := range 12 {
		nVars := 3
		vLB := make([]int32, nVars)
		vUB := make([]int32, nVars)
		for i := range nVars {
			vLB[i] = int32(rng.Intn(3))
			vUB[i] = vLB[i] + int32(2+rng.Intn(3))
		}
		// 5 tasks sharing the 3 start variables via identity, offset, scale, and negation.
		type taskSpec struct {
			varIdx int
			scale  int32
			offset int32
			dur    int32
			dem    int32
		}
		specs := []taskSpec{
			{0, 1, 0, int32(1 + rng.Intn(3)), int32(1 + rng.Intn(3))},
			{0, -1, vUB[0] + vLB[0], int32(1 + rng.Intn(3)), int32(1 + rng.Intn(3))}, // negated shared var
			{0, 2, 0, int32(1 + rng.Intn(2)), int32(1 + rng.Intn(2))},                // scaled shared var
			{1, 1, int32(rng.Intn(2)), int32(1 + rng.Intn(3)), int32(1 + rng.Intn(3))},
			{2, 1, 0, int32(1 + rng.Intn(3)), int32(1 + rng.Intn(3))},
		}
		capVal := int32(3 + rng.Intn(4))

		// Brute-force solution count over underlying vars.
		want := 0
		vals := make([]int32, nVars)
		starts := make([]int32, len(specs))
		durs := make([]int32, len(specs))
		dems := make([]int32, len(specs))
		for i, sp := range specs {
			durs[i] = sp.dur
			dems[i] = sp.dem
		}
		var dfs func(idx int)
		dfs = func(idx int) {
			if idx == nVars {
				for i, sp := range specs {
					starts[i] = sp.scale*vals[sp.varIdx] + sp.offset
				}
				if checkCumulativeSchedule(starts, durs, dems, capVal) {
					want++
				}
				return
			}
			for v := vLB[idx]; v <= vUB[idx]; v++ {
				vals[idx] = v
				dfs(idx + 1)
			}
		}
		dfs(0)

		for _, useCPIP := range []bool{false, true} {
			opts := engine.DefaultOptions
			opts.UseCPIP = useCPIP
			opts.InitialRestartConflicts = 3
			opts.RestartConflictsInc = 3
			s := engine.NewSolver(opts)
			vars := make([]engine.IntVar, nVars)
			for i := range nVars {
				vars[i] = s.NewIntVar(vLB[i], vUB[i])
			}
			tasks := make([]Task, len(specs))
			for i, sp := range specs {
				tasks[i] = Task{
					Start:    vars[sp.varIdx].ScaleBy(sp.scale).OffsetBy(sp.offset),
					Duration: sp.dur,
					Demand:   engine.ConstVar(sp.dem),
				}
			}
			prop := NewTimeTableGHS(tasks, engine.ConstVar(capVal))
			attachTimeTableVerifier(t, prop)
			if err := s.AddPropagator(prop); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}
			got := 0
			st := s.SolveAll(vars, func(sol engine.Solution) bool {
				for i, sp := range specs {
					starts[i] = sol.Value(tasks[i].Start)
					_ = sp
				}
				if !checkCumulativeSchedule(starts, durs, dems, capVal) {
					t.Fatalf("trial %d (useCPIP=%v): invalid shared-start schedule %v", trial, useCPIP, starts)
				}
				got++
				return true
			})
			if want == 0 {
				if st != engine.Unsatisfiable {
					t.Fatalf("trial %d (useCPIP=%v): got %v want Unsatisfiable", trial, useCPIP, st)
				}
			} else if st != engine.Satisfiable || got != want {
				t.Fatalf("trial %d (useCPIP=%v): got (%v, %d) want (Satisfiable, %d)", trial, useCPIP, st, got, want)
			}
		}
	}
}

func TestTimeTableGHSBacktrackRestartAssumptionsStress(t *testing.T) {
	rng := rand.New(rand.NewSource(909))

	for _, cfg := range []struct {
		name    string
		nTasks  int
		varDem  bool
		useCPIP bool
	}{
		{"const_n18_1uip", 18, false, false},
		{"const_n18_cpip", 18, false, true},
		{"const_n28_cpip", 28, false, true},
		{"vardem_n16_1uip", 16, true, false},
		{"vardem_n16_cpip", 16, true, true},
	} {
		t.Run(cfg.name, func(t *testing.T) {
			opts := engine.DefaultOptions
			opts.UseCPIP = cfg.useCPIP
			opts.InitialRestartConflicts = 3
			opts.RestartConflictsInc = 3
			opts.ConflictBeforeReduce = 10
			opts.ConflictBeforeReduceInc = 10
			opts.MaxConflicts = 800
			s := engine.NewSolver(opts)

			n := cfg.nTasks
			horizon := int32(n + 6)
			starts := make([]engine.IntVar, n)
			durs := make([]int32, n)
			demVars := make([]engine.IntVar, n)
			tasks := make([]Task, n)
			for i := range n {
				durs[i] = int32(2 + rng.Intn(4))
				starts[i] = s.NewIntVar(0, horizon-durs[i])
				if cfg.varDem && i%3 == 0 {
					lo := int32(rng.Intn(2))
					demVars[i] = s.NewIntVar(lo, lo+2)
				} else {
					demVars[i] = engine.ConstVar(int32(1 + rng.Intn(3)))
				}
				tasks[i] = Task{Start: starts[i], Duration: durs[i], Demand: demVars[i]}
			}
			var capVar engine.IntVar
			if cfg.varDem {
				capVar = s.NewIntVar(3, 6)
			} else {
				capVar = engine.ConstVar(5)
			}
			makespan := s.NewIntVar(0, horizon)

			// Add precedence chain/DAG edges to induce deep propagation cascades and non-chronological jumps.
			for i := range n {
				if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[i], makespan.Negate()}, -durs[i])); err != nil {
					t.Fatal(err)
				}
				for j := i + 1; j < n; j++ {
					if rng.Intn(6) == 0 {
						if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[i], starts[j].Negate()}, -durs[i])); err != nil {
							t.Fatal(err)
						}
					}
				}
			}

			prop := NewTimeTableGHS(tasks, capVar)
			attachTimeTableVerifier(t, prop)
			if err := s.AddPropagator(prop); err != nil {
				t.Fatal(err)
			}

			// Exercise SolveWithAssumptions with tight and loose bounds (forces repeated backjumps).
			for _, tight := range []int32{horizon / 3, horizon / 2, horizon} {
				st, _ := s.SolveWithAssumptions([]engine.Predicate{makespan.LE(tight)})
				if st == engine.Satisfiable {
					sol := s.Solution()
					gs := make([]int32, n)
					gd := make([]int32, n)
					for i := range n {
						gs[i] = sol.Value(starts[i])
						gd[i] = sol.Value(demVars[i])
					}
					if !checkCumulativeSchedule(gs, durs, gd, sol.Value(capVar)) {
						t.Fatalf("assumptions tight=%d produced invalid schedule", tight)
					}
				}
			}

			// Exercise Minimize with frequent restarts.
			st := s.Minimize(makespan, nil)
			if st == engine.Satisfiable || s.Statistics().Solutions > 0 {
				sol := s.Solution()
				gs := make([]int32, n)
				gd := make([]int32, n)
				for i := range n {
					gs[i] = sol.Value(starts[i])
					gd[i] = sol.Value(demVars[i])
				}
				if !checkCumulativeSchedule(gs, durs, gd, sol.Value(capVar)) {
					t.Fatalf("Minimize produced invalid schedule")
				}
			}
		})
	}
}

// ---------------------------------------------------------------------------
// Microbenchmarks isolating TimeTableGHS scenarios (N = 30, 120, 500)
// ---------------------------------------------------------------------------

// benchTaskLayout describes a synthetic cumulative instance with fixed, MP,
// and slack tasks scaled to N tasks.
type benchTaskLayout struct {
	n      int
	starts []engine.IntVar
	durs   []int32
	dems   []int32
	capVal int32
	mpEnd  int // [0, fixedEnd) fixed, [fixedEnd, mpEnd) MP, [mpEnd, n) slack
	fixEnd int
}

func makeBenchLayout(s *engine.Solver, n int, mpRatio, fixedRatio float64, capVal int32, seed int64) (*TimeTableGHS, benchTaskLayout) {
	rng := rand.New(rand.NewSource(seed))
	starts := make([]engine.IntVar, n)
	durs := make([]int32, n)
	dems := make([]int32, n)
	tasks := make([]Task, n)

	// Place tasks along a timeline with dense enough overlap so mandatory parts
	// reach height 3..4 against capVal = 5 (forcing real filtering sweeps).
	nFixed := int(float64(n) * fixedRatio)
	nMP := int(float64(n) * mpRatio)
	horizon := int32(n*3 + 80)

	for i := range n {
		dur := int32(6 + rng.Intn(4)) // 6..9
		dem := int32(1 + rng.Intn(2)) // 1..2
		// Cluster MPs with stride 3 so adjacent MPs overlap (height ~3..4 <= 5).
		base := int32((i * 3) % int(horizon-dur-20))
		var lb, ub int32
		switch {
		case i < nFixed:
			lb, ub = base, base
		case i < nFixed+nMP:
			// Mandatory part [base+dur-4, base+dur) of length 4.
			lb = base
			ub = base + dur - 4
		default:
			// Wide slack window overlapping nearby MPs without having an MP itself.
			lb = base
			ub = base + dur + 16
		}
		starts[i] = s.NewIntVar(lb, ub)
		durs[i] = dur
		dems[i] = dem
		tasks[i] = Task{Start: starts[i], Duration: dur, Demand: engine.ConstVar(dem)}
	}

	return NewTimeTableGHS(tasks, engine.ConstVar(capVal)), benchTaskLayout{
		n:      n,
		starts: starts,
		durs:   durs,
		dems:   dems,
		capVal: capVal,
		fixEnd: nFixed,
		mpEnd:  nFixed + nMP,
	}
}

type benchDriverProp struct {
	inner     *TimeTableGHS
	fn        func(ctx *engine.PropagationContext) bool
	stopAfter bool
	stopAtDL  int
	stopPred  engine.Predicate
}

func (d *benchDriverProp) Init(ctx *engine.InitContext) error {
	return d.inner.Init(ctx)
}

func (d *benchDriverProp) Propagate(ctx *engine.PropagationContext) bool {
	if d.fn != nil {
		return d.fn(ctx)
	}
	if !d.inner.Propagate(ctx) {
		return false
	}
	if d.stopAfter && (d.stopAtDL == 0 || ctx.DecisionLevel() >= d.stopAtDL) {
		return ctx.Conflict([]engine.Predicate{d.stopPred})
	}
	return true
}

func (d *benchDriverProp) Priority() int {
	return d.inner.Priority()
}

// BenchmarkTimeTableGHSUnchangedProfile measures repeated wakeups when no
// mandatory part changed (e.g. unrelated precedence/slack tightenings and
// self-wakeups).
func BenchmarkTimeTableGHSUnchangedProfile(b *testing.B) {
	for _, n := range []int{30, 120, 500} {
		b.Run(fmt.Sprintf("n=%d", n), func(b *testing.B) {
			s := engine.NewSolver()
			prop, layout := makeBenchLayout(s, n, 0.4, 0.0, 6, 101)
			var benchErr error
			driver := &benchDriverProp{inner: prop}
			driver.fn = func(ctx *engine.PropagationContext) bool {
				if !prop.Propagate(ctx) {
					benchErr = fmt.Errorf("unexpected root conflict")
					return false
				}
				return true
			}
			if err := s.AddPropagator(driver); err != nil {
				b.Fatal(err)
			}
			if benchErr != nil {
				b.Fatal(benchErr)
			}
			trigger := layout.starts[n-1].GE(0)
			driver.fn = func(ctx *engine.PropagationContext) bool {
				if !prop.Propagate(ctx) {
					benchErr = fmt.Errorf("unexpected warmup conflict")
					return false
				}
				b.ResetTimer()
				for i := 0; i < b.N; i++ {
					if !prop.Propagate(ctx) {
						benchErr = fmt.Errorf("unexpected conflict at iter %d", i)
						return false
					}
				}
				b.StopTimer()
				return ctx.Conflict([]engine.Predicate{trigger})
			}
			s.SolveWithAssumptions([]engine.Predicate{trigger})
			if benchErr != nil {
				b.Fatal(benchErr)
			}
		})
	}
}

// BenchmarkTimeTableGHSUnchangedProfileNewTrail measures wakeups where the
// trail grows (non-MP slack bound changed) so the TrailLen() self-wakeup
// shortcut does not fire, exercising the MP dirty-check path.
func BenchmarkTimeTableGHSUnchangedProfileNewTrail(b *testing.B) {
	for _, n := range []int{30, 120, 500} {
		b.Run(fmt.Sprintf("n=%d", n), func(b *testing.B) {
			s := engine.NewSolver()
			prop, layout := makeBenchLayout(s, n, 0.4, 0.0, 6, 102)
			slackIdx := n - 1
			slack := layout.starts[slackIdx]
			baseLB := int32((slackIdx * 3) % (n*3 + 80 - int(layout.durs[slackIdx]) - 20))
			assump := slack.GE(baseLB + 1) // tightens LB by 1 without creating an MP
			driver := &benchDriverProp{inner: prop, stopAfter: true, stopAtDL: 1, stopPred: assump}
			if err := s.AddPropagator(driver); err != nil {
				b.Fatal(err)
			}
			s.SolveWithAssumptions([]engine.Predicate{assump})
			b.ResetTimer()
			for b.Loop() {
				s.SolveWithAssumptions([]engine.Predicate{assump})
			}
		})
	}
}

// BenchmarkTimeTableGHSIncremental1MP measures forward addition of a single
// mandatory part followed by a 1-level backtrack.
func BenchmarkTimeTableGHSIncremental1MP(b *testing.B) {
	for _, n := range []int{30, 120, 500} {
		b.Run(fmt.Sprintf("n=%d", n), func(b *testing.B) {
			s := engine.NewSolver()
			prop, layout := makeBenchLayout(s, n, 0.4, 0.0, 6, 103)
			target := layout.n - 1
			baseLB := int32((target * 3) % (n*3 + 80 - int(layout.durs[target]) - 20))
			// Force target task to have a mandatory part of length 2.
			assump := layout.starts[target].LE(baseLB + layout.durs[target] - 2)
			driver := &benchDriverProp{inner: prop, stopAfter: true, stopAtDL: 1, stopPred: assump}
			if err := s.AddPropagator(driver); err != nil {
				b.Fatal(err)
			}
			s.SolveWithAssumptions([]engine.Predicate{assump})
			b.ResetTimer()
			for b.Loop() {
				s.SolveWithAssumptions([]engine.Predicate{assump})
			}
		})
	}
}

// BenchmarkTimeTableGHSMostlyFixed measures propagation when 80% of tasks are
// fixed and 20% remain unfixed.
func BenchmarkTimeTableGHSMostlyFixed(b *testing.B) {
	for _, n := range []int{30, 120, 500} {
		b.Run(fmt.Sprintf("n=%d", n), func(b *testing.B) {
			s := engine.NewSolver()
			prop, layout := makeBenchLayout(s, n, 0.0, 0.8, 6, 104)
			target := layout.n - 1
			baseLB := int32((target * 3) % (n*3 + 80 - int(layout.durs[target]) - 20))
			assump := layout.starts[target].GE(baseLB + 1)
			driver := &benchDriverProp{inner: prop, stopAfter: true, stopAtDL: 1, stopPred: assump}
			if err := s.AddPropagator(driver); err != nil {
				b.Fatal(err)
			}
			s.SolveWithAssumptions([]engine.Predicate{assump})
			b.ResetTimer()
			for b.Loop() {
				s.SolveWithAssumptions([]engine.Predicate{assump})
			}
		})
	}
}

// BenchmarkTimeTableGHSFullRebuild measures full profile reconstruction +
// bidirectional sweeps after large multi-task changes.
func BenchmarkTimeTableGHSFullRebuild(b *testing.B) {
	for _, n := range []int{30, 120, 500} {
		b.Run(fmt.Sprintf("n=%d", n), func(b *testing.B) {
			s := engine.NewSolver()
			prop, layout := makeBenchLayout(s, n, 0.4, 0.0, 6, 105)
			k := min(8, layout.n-layout.mpEnd)
			assumps := make([]engine.Predicate, k)
			for j := range k {
				idx := layout.mpEnd + j
				baseLB := int32((idx * 3) % (n*3 + 80 - int(layout.durs[idx]) - 20))
				assumps[j] = layout.starts[idx].LE(baseLB + layout.durs[idx] - 2)
			}
			driver := &benchDriverProp{inner: prop, stopAfter: true, stopAtDL: k, stopPred: assumps[0]}
			if err := s.AddPropagator(driver); err != nil {
				b.Fatal(err)
			}
			s.SolveWithAssumptions(assumps)
			b.ResetTimer()
			for b.Loop() {
				s.SolveWithAssumptions(assumps)
			}
		})
	}
}

func TestTimeTableGHSSteadyStateZeroAlloc(t *testing.T) {
	s := engine.NewSolver()
	prop, _ := makeBenchLayout(s, 30, 0.4, 0.0, 6, 202)
	var gotCtxAllocs float64
	driver := &benchDriverProp{inner: prop}
	driver.fn = func(ctx *engine.PropagationContext) bool {
		if !prop.Propagate(ctx) {
			return false
		}
		gotCtxAllocs = testing.AllocsPerRun(50, func() {
			if !prop.Propagate(ctx) {
				t.Fatal("unexpected conflict during zero-alloc check")
			}
		})
		return true
	}
	if err := s.AddPropagator(driver); err != nil {
		t.Fatal(err)
	}
	if gotCtxAllocs != 0 {
		t.Fatalf("steady-state Propagate allocated %.1f times/run, want 0", gotCtxAllocs)
	}
}

func TestTimeTableGHSMandatoryDemandFiltering(t *testing.T) {
	t.Run("fixed capacity and fixed tasks omit demand_i LB from reason", func(t *testing.T) {
		// Both tasks are fixed (maxUnfixedDem == 0), exercising the early-skip guard too.
		s := engine.NewSolver()
		s0 := s.NewIntVar(2, 2)
		s1 := s.NewIntVar(2, 2)
		d1 := s.NewIntVar(1, 10)
		tasks := []Task{
			{Start: s0, Duration: 3, Demand: engine.ConstVar(4)},
			{Start: s1, Duration: 3, Demand: d1},
		}
		prop := NewTimeTableGHS(tasks, engine.ConstVar(6))
		sawDemandUB := false
		attachTimeTableVerifier(t, prop)
		origCheckPost := prop.debug.checkPost
		prop.debug.checkPost = func(p *TimeTableGHS, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
			origCheckPost(p, ctx, pred, reason)
			if !d1.IsConst() && pred.Domain() == d1.ID && pred.Kind() == engine.PredLE {
				sawDemandUB = true
				if pred.Value() != 2 {
					t.Fatalf("got demand UB %d, want 2", pred.Value())
				}
				for _, r := range reason {
					if r.Domain() == d1.ID && r.Kind() == engine.PredGE {
						t.Fatalf("mandatory demand reason must not include demand_i LB %s (reason=%v)", r, reason)
					}
				}
			}
		}

		var gotUB int32 = -1
		driver := &benchDriverProp{inner: prop}
		driver.fn = func(ctx *engine.PropagationContext) bool {
			if !prop.Propagate(ctx) {
				return false
			}
			gotUB = ctx.UpperBound(d1)
			return true
		}
		if err := s.AddPropagator(driver); err != nil {
			t.Fatal(err)
		}
		if !sawDemandUB || gotUB != 2 {
			t.Fatalf("sawDemandUB=%v gotUB=%d, want (true, 2)", sawDemandUB, gotUB)
		}
	})

	t.Run("variable capacity and slack lifting", func(t *testing.T) {
		// Task 0 has MP [2, 5) with demand in [3, 6], Task 1 has MP [2, 4) with demand in [2, 9].
		// Cap in [1, 8]. Task 1 must be tightened to <= 8 - 3 = 5 at root without including d1 LB.
		s := engine.NewSolver()
		s0 := s.NewIntVar(1, 2) // dur 4 => MP [2, 5)
		d0 := s.NewIntVar(3, 6)
		s1 := s.NewIntVar(2, 2) // dur 2 => MP [2, 4)
		d1 := s.NewIntVar(2, 9)
		capVar := s.NewIntVar(1, 8)
		prop := NewTimeTableGHS([]Task{
			{Start: s0, Duration: 4, Demand: d0},
			{Start: s1, Duration: 2, Demand: d1},
		}, capVar)

		sawD1UB := false
		attachTimeTableVerifier(t, prop)
		origCheckPost := prop.debug.checkPost
		prop.debug.checkPost = func(p *TimeTableGHS, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
			origCheckPost(p, ctx, pred, reason)
			if pred.Domain() == d1.ID && pred.Kind() == engine.PredLE {
				sawD1UB = true
				for _, r := range reason {
					if r.Domain() == d1.ID && r.Kind() == engine.PredGE {
						t.Fatalf("reason for %s unexpectedly contained demand_1 LB %s", pred, r)
					}
				}
			}
		}

		var gotD1UB, gotD0UB int32 = -1, -1
		driver := &benchDriverProp{inner: prop}
		driver.fn = func(ctx *engine.PropagationContext) bool {
			if !prop.Propagate(ctx) {
				return false
			}
			gotD0UB = ctx.UpperBound(d0)
			gotD1UB = ctx.UpperBound(d1)
			return true
		}
		if err := s.AddPropagator(driver); err != nil {
			t.Fatal(err)
		}
		if !sawD1UB || gotD1UB != 5 || gotD0UB != 6 {
			t.Fatalf("sawD1UB=%v gotD0UB=%d gotD1UB=%d, want (true, 6, 5)", sawD1UB, gotD0UB, gotD1UB)
		}
	})

	t.Run("non-zero single-task excess and scaled demand views", func(t *testing.T) {
		// Task 0 has MP [0, 2) with Demand = 2*d0 in [2, 12], cap = 5.
		// No other task overlaps, so effOther == 0 -> Demand <= 5 -> d0 <= 2.
		// Task 1 is fixed [5, 7) dem 2, Task 2 is fixed [5, 7) with negated demand view 10 - d2 in [1, 10], cap = 5.
		// So 10 - d2 <= 3 -> d2 >= 7.
		s := engine.NewSolver()
		d0 := s.NewIntVar(1, 6)
		d2Raw := s.NewIntVar(0, 9) // 10 - d2Raw in [1, 10]
		prop := NewTimeTableGHS([]Task{
			{Start: s.NewIntVar(0, 0), Duration: 2, Demand: d0.ScaleBy(2)},
			{Start: s.NewIntVar(5, 5), Duration: 2, Demand: engine.ConstVar(2)},
			{Start: s.NewIntVar(5, 5), Duration: 2, Demand: d2Raw.Negate().OffsetBy(10)},
		}, engine.ConstVar(5))
		attachTimeTableVerifier(t, prop)

		var gotD0UB, gotD2RawLB int32 = -1, -1
		driver := &benchDriverProp{inner: prop}
		driver.fn = func(ctx *engine.PropagationContext) bool {
			if !prop.Propagate(ctx) {
				return false
			}
			gotD0UB = ctx.UpperBound(d0)
			gotD2RawLB = ctx.LowerBound(d2Raw)
			return true
		}
		if err := s.AddPropagator(driver); err != nil {
			t.Fatal(err)
		}
		if gotD0UB != 2 || gotD2RawLB != 7 {
			t.Fatalf("got d0 UB=%d d2Raw LB=%d, want (2, 7)", gotD0UB, gotD2RawLB)
		}
	})

	t.Run("incremental delta path triggers demand UB filtering", func(t *testing.T) {
		s := engine.NewSolver()
		s0 := s.NewIntVar(0, 4) // no MP at root (dur 2)
		s1 := s.NewIntVar(2, 2) // MP [2, 4), demand in [1, 10]
		d1 := s.NewIntVar(1, 10)
		prop := NewTimeTableGHS([]Task{
			{Start: s0, Duration: 2, Demand: engine.ConstVar(4)},
			{Start: s1, Duration: 2, Demand: d1},
		}, engine.ConstVar(6))
		attachTimeTableVerifier(t, prop)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		// Pushing s0 to 2 creates a 1-MP incremental delta requiring d1 <= 2.
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{s0.EQ(2), d1.GE(3)}); st != engine.Unsatisfiable {
			t.Fatalf("expected Unsatisfiable with s0==2 and d1>=3, got %v", st)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{s0.EQ(2), d1.EQ(2)}); st != engine.Satisfiable {
			t.Fatalf("expected Satisfiable with s0==2 and d1==2, got %v", st)
		}
	})
}

func TestTimeTableGHSTaskStateSize(t *testing.T) {
	if got := unsafe.Sizeof(taskState{}); got != 64 {
		t.Fatalf("unsafe.Sizeof(taskState{}) = %d, want 64", got)
	}
}
