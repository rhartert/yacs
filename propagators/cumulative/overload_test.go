package cumulative

import (
	"math"
	"math/rand"
	"slices"
	"testing"
	"unsafe"

	"github.com/rhartert/yacs/engine"
	"github.com/rhartert/yacs/propagators"
)

func TestOverloadCheckerTaskStateSize(t *testing.T) {
	if got := unsafe.Sizeof(overloadTask{}); got != 64 {
		t.Fatalf("sizeof(overloadTask) = %d, want 64", got)
	}
}

func TestOverloadCheckerDirectAndEdgeCases(t *testing.T) {
	t.Run("negative duration returns Init error", func(t *testing.T) {
		s := engine.NewSolver()
		x := s.NewIntVar(0, 5)
		err := s.AddPropagator(NewOverloadChecker([]Task{
			{Start: x, Duration: -1, Demand: engine.ConstVar(1)},
		}, engine.ConstVar(2)))
		if err == nil {
			t.Fatal("expected error for negative task duration, got nil")
		}
	})

	t.Run("zero duration and zero demand tasks are inert", func(t *testing.T) {
		s := engine.NewSolver()
		s0 := s.NewIntVar(0, 2)
		s1 := s.NewIntVar(0, 2)
		s2 := s.NewIntVar(0, 2)
		tasks := []Task{
			{Start: s0, Duration: 0, Demand: engine.ConstVar(100)},
			{Start: s1, Duration: 5, Demand: engine.ConstVar(0)},
			{Start: s2, Duration: 2, Demand: engine.ConstVar(3)},
		}
		if err := s.AddPropagator(NewOverloadChecker(tasks, engine.ConstVar(3))); err != nil {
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
		if err := s.AddPropagator(NewOverloadChecker(nil, capVar)); err != nil {
			t.Fatal(err)
		}
		if st := s.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("negative capacity status=%v, want Unsatisfiable", st)
		}
	})

	t.Run("priority drains after TimeTableGHS", func(t *testing.T) {
		p := NewOverloadChecker(nil, engine.ConstVar(1))
		if p.Priority() != engine.PriorityGlobal+1 {
			t.Fatalf("Priority()=%d, want %d", p.Priority(), engine.PriorityGlobal+1)
		}
	})

	t.Run("overflow bounds skipped safely without panic", func(t *testing.T) {
		s := engine.NewSolver()
		s0 := s.NewIntVar(math.MinInt32/4, math.MinInt32/4)
		s1 := s.NewIntVar(math.MaxInt32/4, math.MaxInt32/4)
		d0 := s.NewIntVar(math.MaxInt32/2, math.MaxInt32/2)
		d1 := s.NewIntVar(math.MaxInt32/2, math.MaxInt32/2)
		capVar := s.NewIntVar(math.MaxInt32/2, math.MaxInt32/2)
		tasks := []Task{
			{Start: s0, Duration: math.MaxInt32 / 2, Demand: d0},
			{Start: s1, Duration: math.MaxInt32 / 2, Demand: d1},
		}
		if err := s.AddPropagator(NewOverloadChecker(tasks, capVar)); err != nil {
			t.Fatal(err)
		}
		if st := s.Solve(); st != engine.Satisfiable {
			t.Fatalf("status=%v, want Satisfiable", st)
		}
	})

	t.Run("negative start times handled cleanly", func(t *testing.T) {
		// All inside [-5, -1) (len 4): total energy = 3*2 + 2*2 = 10 > 2*4 = 8.
		s := engine.NewSolver()
		s0 := s.NewIntVar(-5, -3)
		s1 := s.NewIntVar(-5, -3)
		tasks := []Task{
			{Start: s0, Duration: 2, Demand: engine.ConstVar(3)},
			{Start: s1, Duration: 2, Demand: engine.ConstVar(2)},
		}
		prop := NewOverloadChecker(tasks, engine.ConstVar(2))
		prop.debug = overloadTestNewDebugChecker(t)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if st := s.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("status=%v, want Unsatisfiable", st)
		}
		if dec := s.Statistics().Decisions; dec != 0 {
			t.Fatalf("decisions=%d, want 0", dec)
		}
	})

	t.Run("root overload conflict without mandatory parts", func(t *testing.T) {
		// Window [0, 4) has capacity energy 3*4 = 12; task energy = 4 + 4 + 6 = 14.
		s := engine.NewSolver()
		s0 := s.NewIntVar(0, 2)
		s1 := s.NewIntVar(0, 2)
		s2 := s.NewIntVar(0, 2)
		tasks := []Task{
			{Start: s0, Duration: 2, Demand: engine.ConstVar(2)},
			{Start: s1, Duration: 2, Demand: engine.ConstVar(2)},
			{Start: s2, Duration: 2, Demand: engine.ConstVar(3)},
		}
		prop := NewOverloadChecker(tasks, engine.ConstVar(3))
		prop.debug = overloadTestNewDebugChecker(t)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if st := s.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("status=%v, want Unsatisfiable", st)
		}
		if dec := s.Statistics().Decisions; dec != 0 {
			t.Fatalf("decisions=%d, want 0", dec)
		}
	})

	t.Run("capacity lower-bound explanation omits capacity upper bound", func(t *testing.T) {
		// Forced inside [0, 4), total energy = 9 -> ceil(9/4) = 3.
		s := engine.NewSolver()
		s0 := s.NewIntVar(0, 5)
		s1 := s.NewIntVar(0, 5)
		s2 := s.NewIntVar(0, 5)
		capVar := s.NewIntVar(1, 10)
		tasks := []Task{
			{Start: s0, Duration: 2, Demand: engine.ConstVar(2)},
			{Start: s1, Duration: 2, Demand: engine.ConstVar(2)},
			{Start: s2, Duration: 1, Demand: engine.ConstVar(1)},
		}
		sawCapLB := false
		prop := NewOverloadChecker(tasks, capVar)
		baseDebug := overloadTestNewDebugChecker(t)
		prop.debug = &overloadDebug{
			checkPost: func(p *OverloadChecker, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
				baseDebug.checkPost(p, ctx, pred, reason)
				if pred.Domain() == capVar.ID && pred.Kind() == engine.PredGE && pred.Value() == 3 {
					sawCapLB = true
					for _, r := range reason {
						if r.Domain() == capVar.ID {
							t.Fatalf("capacity-LB reason must not reference capacity, got %v", reason)
						}
					}
				}
			},
			checkConflict: baseDebug.checkConflict,
		}
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		st, _ := s.SolveWithAssumptions([]engine.Predicate{
			s0.LE(2), s1.LE(2), s2.LE(3), capVar.LE(5),
		})
		if st != engine.Satisfiable {
			t.Fatalf("status=%v, want Satisfiable", st)
		}
		if !sawCapLB {
			t.Fatal("expected Theta-tree to tighten capacity >= 3")
		}
		decBefore := s.Statistics().Decisions
		stUnsat, _ := s.SolveWithAssumptions([]engine.Predicate{
			s0.LE(2), s1.LE(2), s2.LE(3), capVar.LE(2),
		})
		if stUnsat != engine.Unsatisfiable {
			t.Fatalf("cap<=2 status=%v, want Unsatisfiable", stUnsat)
		}
		if dec := s.Statistics().Decisions - decBefore; dec != 0 {
			t.Fatalf("decisions=%d, want 0", dec)
		}
	})

	t.Run("excess-based explanation drops irrelevant non-root contributor and lifts windows", func(t *testing.T) {
		// Window [0, 4), cap = 3 -> capEnergy = 12.
		//   t0 (root): [0, 2], dur=2, dem=3 (e=6)
		//   t1 (root): [0, 1], dur=3, dem=3 (e=9)
		//   t2 (non-root via assumption): [0, 10], dur=1, dem=1 (e=1)
		// Total = 16, excess = 4 -> t2 dropped and remaining slack lifts t0/t1.
		s := engine.NewSolver()
		s0 := s.NewIntVar(0, 2)
		s1 := s.NewIntVar(0, 1)
		s2 := s.NewIntVar(0, 10)
		tasks := []Task{
			{Start: s0, Duration: 2, Demand: engine.ConstVar(3)},
			{Start: s1, Duration: 3, Demand: engine.ConstVar(3)},
			{Start: s2, Duration: 1, Demand: engine.ConstVar(1)},
		}
		sawConflict := false
		prop := NewOverloadChecker(tasks, engine.ConstVar(3))
		baseDebug := overloadTestNewDebugChecker(t)
		prop.debug = &overloadDebug{
			checkPost: baseDebug.checkPost,
			checkConflict: func(p *OverloadChecker, ctx *engine.PropagationContext, reason []engine.Predicate) {
				baseDebug.checkConflict(p, ctx, reason)
				sawConflict = true
				for _, r := range reason {
					if r.Domain() == s2.ID {
						t.Fatalf("irrelevant low-energy task s2 must be dropped from reason, got %v", reason)
					}
				}
			},
		}
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		st, _ := s.SolveWithAssumptions([]engine.Predicate{s2.LE(3)})
		if st != engine.Unsatisfiable {
			t.Fatalf("status=%v, want Unsatisfiable", st)
		}
		if !sawConflict {
			t.Fatal("expected conflict hook to fire")
		}
	})

	t.Run("backtrack to same TrailLen does not falsely skip sweep", func(t *testing.T) {
		s := engine.NewSolver()
		s0 := s.NewIntVar(0, 6)
		s1 := s.NewIntVar(0, 6)
		s2 := s.NewIntVar(0, 6)
		tasks := []Task{
			{Start: s0, Duration: 2, Demand: engine.ConstVar(2)},
			{Start: s1, Duration: 2, Demand: engine.ConstVar(2)},
			{Start: s2, Duration: 2, Demand: engine.ConstVar(3)},
		}
		prop := NewOverloadChecker(tasks, engine.ConstVar(3))
		prop.debug = overloadTestNewDebugChecker(t)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}

		// Round 1: feasible at 3 assumptions (trailLen == 3).
		st1, _ := s.SolveWithAssumptions([]engine.Predicate{s0.GE(3), s1.GE(3), s2.GE(3)})
		if st1 != engine.Satisfiable {
			t.Fatalf("round 1 status=%v, want Satisfiable", st1)
		}

		// Round 2: backtracked and re-assumed with exact same count (trailLen == 3),
		// now overloading [0, 4). Must NOT skip due to stale lastTrailLen.
		decBefore := s.Statistics().Decisions
		st2, _ := s.SolveWithAssumptions([]engine.Predicate{s0.LE(2), s1.LE(2), s2.LE(2)})
		if st2 != engine.Unsatisfiable {
			t.Fatalf("round 2 status=%v, want Unsatisfiable", st2)
		}
		if dec := s.Statistics().Decisions - decBefore; dec != 0 {
			t.Fatalf("round 2 decisions=%d, want 0 (must catch overload immediately)", dec)
		}
	})
}

func TestOverloadCheckerBruteForceAndExplanationOracleConstant(t *testing.T) {
	rng := rand.New(rand.NewSource(707))

	for trial := range 40 {
		nTasks := 4
		lbs := make([]int32, nTasks)
		ubs := make([]int32, nTasks)
		durs := make([]int32, nTasks)
		dems := make([]int32, nTasks)
		negStart := make([]bool, nTasks)
		for i := range nTasks {
			lbs[i] = int32(rng.Intn(3))
			ubs[i] = lbs[i] + int32(rng.Intn(4)+1)
			durs[i] = int32(rng.Intn(4))
			dems[i] = int32(rng.Intn(4))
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
			prop := NewOverloadChecker(tasks, engine.ConstVar(capVal))
			prop.debug = overloadTestNewDebugChecker(t)
			if err := s.AddPropagator(prop); err != nil {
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
				t.Fatalf("trial %d (useCPIP=%v): status=%v got=%d, want Satisfiable %d",
					trial, useCPIP, st, got, want)
			}
		}
	}
}

func TestOverloadCheckerVariableDemandsAndCapacityOracle(t *testing.T) {
	rng := rand.New(rand.NewSource(808))

	for trial := range 30 {
		nTasks := 3
		sLBs := make([]int32, nTasks)
		sUBs := make([]int32, nTasks)
		durs := make([]int32, nTasks)
		dLBs := make([]int32, nTasks)
		dUBs := make([]int32, nTasks)
		for i := range nTasks {
			sLBs[i] = int32(rng.Intn(3))
			sUBs[i] = sLBs[i] + int32(rng.Intn(3))
			durs[i] = int32(1 + rng.Intn(3))
			dLBs[i] = int32(rng.Intn(2))
			dUBs[i] = dLBs[i] + int32(rng.Intn(3))
		}
		capLB := int32(rng.Intn(3))
		capUB := capLB + int32(rng.Intn(3))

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
			for sv := sLBs[idx]; sv <= sUBs[idx]; sv++ {
				starts[idx] = sv
				for dv := dLBs[idx]; dv <= dUBs[idx]; dv++ {
					dems[idx] = dv
					dfs(idx + 1)
				}
			}
		}
		dfs(0)

		s := engine.NewSolver()
		allVars := make([]engine.IntVar, 0, 2*nTasks+1)
		tasks := make([]Task, nTasks)
		for i := range nTasks {
			sv := s.NewIntVar(sLBs[i], sUBs[i])
			dv := s.NewIntVar(dLBs[i], dUBs[i])
			allVars = append(allVars, sv, dv)
			tasks[i] = Task{Start: sv, Duration: durs[i], Demand: dv}
		}
		capVar := s.NewIntVar(capLB, capUB)
		allVars = append(allVars, capVar)

		if err := s.AddPropagator(NewTimeTableGHS(tasks, capVar)); err != nil {
			t.Fatalf("trial %d: %v", trial, err)
		}
		prop := NewOverloadChecker(tasks, capVar)
		prop.debug = overloadTestNewDebugChecker(t)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatalf("trial %d: %v", trial, err)
		}

		got := 0
		st := s.SolveAll(allVars, func(sol engine.Solution) bool {
			gs := make([]int32, nTasks)
			gd := make([]int32, nTasks)
			for i := range nTasks {
				gs[i] = sol.Value(tasks[i].Start)
				gd[i] = sol.Value(tasks[i].Demand)
			}
			if !checkCumulativeSchedule(gs, durs, gd, sol.Value(capVar)) {
				t.Errorf("trial %d: invalid solution starts=%v dems=%v cap=%d", trial, gs, gd, sol.Value(capVar))
			}
			got++
			return true
		})
		if want == 0 {
			if st != engine.Unsatisfiable {
				t.Fatalf("trial %d: status=%v, want Unsatisfiable", trial, st)
			}
		} else if st != engine.Satisfiable || got != want {
			t.Fatalf("trial %d: status=%v got=%d, want Satisfiable %d", trial, st, got, want)
		}
	}
}

func TestOverloadCheckerSharedStartsAndAffineViews(t *testing.T) {
	s := engine.NewSolver()
	x := s.NewIntVar(0, 6)
	y := s.NewIntVar(-6, 0)
	z := s.NewIntVar(0, 3)
	capVar := s.NewIntVar(1, 5)
	tasks := []Task{
		{Start: x, Duration: 3, Demand: engine.ConstVar(2)},
		{Start: x.OffsetBy(1), Duration: 2, Demand: engine.ConstVar(2)},
		{Start: y.Negate(), Duration: 3, Demand: engine.ConstVar(2)},
		{Start: z.ScaleBy(2), Duration: 2, Demand: engine.ConstVar(2)},
	}
	if err := s.AddPropagator(NewTimeTableGHS(tasks, capVar)); err != nil {
		t.Fatal(err)
	}
	prop := NewOverloadChecker(tasks, capVar)
	prop.debug = overloadTestNewDebugChecker(t)
	if err := s.AddPropagator(prop); err != nil {
		t.Fatal(err)
	}

	if st := s.Minimize(capVar, nil); st != engine.Satisfiable || s.Value(capVar) != 4 {
		t.Fatalf("min(cap) = (%v, %d), want (Satisfiable, 4)", st, s.Value(capVar))
	}
}

func TestOverloadCheckerBacktrackRestartAssumptionsStress(t *testing.T) {
	rng := rand.New(rand.NewSource(909))
	opts := engine.DefaultOptions
	opts.UseCPIP = true
	opts.InitialRestartConflicts = 16
	s := engine.NewSolver(opts)

	const nTasks = 6
	starts := make([]engine.IntVar, nTasks)
	tasks := make([]Task, nTasks)
	for i := range nTasks {
		starts[i] = s.NewIntVar(0, 10)
		dur := int32(2 + rng.Intn(3))
		dem := s.NewIntVar(1, 3)
		tasks[i] = Task{Start: starts[i], Duration: dur, Demand: dem}
	}
	capVar := s.NewIntVar(3, 5)

	if err := s.AddPropagator(NewTimeTableGHS(tasks, capVar)); err != nil {
		t.Fatal(err)
	}
	prop := NewOverloadChecker(tasks, capVar)
	prop.debug = overloadTestNewDebugChecker(t)
	if err := s.AddPropagator(prop); err != nil {
		t.Fatal(err)
	}

	for round := range 25 {
		assumptions := []engine.Predicate{
			capVar.LE(int32(3 + rng.Intn(3))),
			starts[rng.Intn(nTasks)].LE(int32(rng.Intn(6))),
		}
		st, _ := s.SolveWithAssumptions(assumptions)
		if st == engine.Satisfiable {
			gs := make([]int32, nTasks)
			gd := make([]int32, nTasks)
			dr := make([]int32, nTasks)
			for i := range nTasks {
				gs[i] = s.Value(tasks[i].Start)
				gd[i] = s.Value(tasks[i].Demand)
				dr[i] = tasks[i].Duration
			}
			if !checkCumulativeSchedule(gs, dr, gd, s.Value(capVar)) {
				t.Fatalf("round %d: invalid solution", round)
			}
		} else if st != engine.Unsatisfiable {
			t.Fatalf("round %d: unexpected status %v", round, st)
		}
	}
}

func TestOverloadCheckerMiniRCPSPOptimum(t *testing.T) {
	durs := []int32{3, 2, 4, 2, 3, 2}
	dems := []int32{2, 2, 1, 3, 2, 2}
	const capVal int32 = 4
	preds := [][2]int{{0, 2}, {0, 3}, {1, 3}, {2, 4}, {3, 5}}
	const horizon int32 = 16

	solve := func(withOC, useCPIP bool) int32 {
		s := engine.NewSolver(engine.Options{UseCPIP: useCPIP})
		starts := make([]engine.IntVar, len(durs))
		tasks := make([]Task, len(durs))
		for i := range durs {
			starts[i] = s.NewIntVar(0, horizon-durs[i])
			tasks[i] = Task{Start: starts[i], Duration: durs[i], Demand: engine.ConstVar(dems[i])}
		}
		makespan := s.NewIntVar(0, horizon)
		for i := range durs {
			if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[i], makespan.Negate()}, -durs[i])); err != nil {
				t.Fatal(err)
			}
		}
		for _, e := range preds {
			u, v := e[0], e[1]
			if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[u], starts[v].Negate()}, -durs[u])); err != nil {
				t.Fatal(err)
			}
		}
		if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(capVal))); err != nil {
			t.Fatal(err)
		}
		if withOC {
			oc := NewOverloadChecker(tasks, engine.ConstVar(capVal))
			oc.debug = overloadTestNewDebugChecker(t)
			if err := s.AddPropagator(oc); err != nil {
				t.Fatal(err)
			}
		}
		if st := s.Minimize(makespan, nil); st != engine.Satisfiable {
			t.Fatalf("withOC=%v useCPIP=%v: status=%v, want Satisfiable", withOC, useCPIP, st)
		}
		gs := make([]int32, len(durs))
		for i := range durs {
			gs[i] = s.Value(starts[i])
		}
		if !checkCumulativeSchedule(gs, durs, dems, capVal) {
			t.Fatalf("withOC=%v useCPIP=%v: invalid cumulative schedule %v", withOC, useCPIP, gs)
		}
		for _, e := range preds {
			if gs[e[0]]+durs[e[0]] > gs[e[1]] {
				t.Fatalf("withOC=%v useCPIP=%v: precedence %d->%d violated", withOC, useCPIP, e[0], e[1])
			}
		}
		return s.Value(makespan)
	}

	wantOpt := solve(false, true)
	if got := solve(true, true); got != wantOpt {
		t.Fatalf("OverloadChecker optimum (CPIP)=%d, TT optimum=%d", got, wantOpt)
	}
	if got := solve(true, false); got != wantOpt {
		t.Fatalf("OverloadChecker optimum (1UIP)=%d, TT optimum=%d", got, wantOpt)
	}
}

type overloadDriverProp struct {
	inner *OverloadChecker
	fn    func(ctx *engine.PropagationContext) bool
}

func (d *overloadDriverProp) Priority() int                      { return d.inner.Priority() }
func (d *overloadDriverProp) Init(ctx *engine.InitContext) error { return d.inner.Init(ctx) }
func (d *overloadDriverProp) Propagate(ctx *engine.PropagationContext) bool {
	return d.fn(ctx)
}

func TestOverloadCheckerSteadyStateZeroAlloc(t *testing.T) {
	rng := rand.New(rand.NewSource(2026))
	s := engine.NewSolver()
	const nTasks = 24
	tasks := make([]Task, nTasks)
	for i := range nTasks {
		lb := int32(rng.Intn(30))
		ub := lb + int32(4+rng.Intn(8))
		dur := int32(2 + rng.Intn(5))
		dem := int32(1 + rng.Intn(3))
		tasks[i] = Task{
			Start:    s.NewIntVar(lb, ub),
			Duration: dur,
			Demand:   engine.ConstVar(dem),
		}
	}
	prop := NewOverloadChecker(tasks, engine.ConstVar(12))

	var skipAllocs, sweepAllocs float64
	driver := &overloadDriverProp{inner: prop}
	driver.fn = func(ctx *engine.PropagationContext) bool {
		if !prop.Propagate(ctx) {
			return false
		}
		skipAllocs = testing.AllocsPerRun(50, func() {
			if !prop.Propagate(ctx) {
				t.Fatal("unexpected conflict during skip zero-alloc check")
			}
		})
		sweepAllocs = testing.AllocsPerRun(50, func() {
			prop.lastTrailLen = -1
			if !prop.Propagate(ctx) {
				t.Fatal("unexpected conflict during sweep zero-alloc check")
			}
		})
		return true
	}
	if err := s.AddPropagator(driver); err != nil {
		t.Fatal(err)
	}
	if skipAllocs != 0 {
		t.Fatalf("same-trail skip allocated %.1f times/run, want 0", skipAllocs)
	}
	if sweepAllocs != 0 {
		t.Fatalf("full Theta-tree sweep allocated %.1f times/run, want 0", sweepAllocs)
	}
}

func overloadTestNewDebugChecker(t *testing.T) *overloadDebug {
	t.Helper()
	return &overloadDebug{
		checkPost: func(p *OverloadChecker, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
			verifyOverloadReason(t, p, ctx, pred, reason, false)
		},
		checkConflict: func(p *OverloadChecker, ctx *engine.PropagationContext, reason []engine.Predicate) {
			verifyOverloadReason(t, p, ctx, engine.NoPredicate, reason, true)
		},
	}
}

// verifyOverloadReason checks that every predicate in reason is entailed on
// ctx and that intersecting root domains with reason (plus pred.Not() for
// non-conflict posts) yields an energetic overload over some interval [a, b).
func verifyOverloadReason(
	t *testing.T,
	p *OverloadChecker,
	ctx *engine.PropagationContext,
	pred engine.Predicate,
	reason []engine.Predicate,
	isConflict bool,
) {
	t.Helper()
	domLB := make(map[engine.DomainID]int64, len(reason)+2)
	domUB := make(map[engine.DomainID]int64, len(reason)+2)

	for _, r := range reason {
		if !ctx.IsTrue(r) {
			t.Fatalf("unsound reason: literal %v is not true on current trail (isConflict=%v pred=%v reason=%v)",
				r, isConflict, pred, reason)
		}
		if applyPredToDomBounds(domLB, domUB, ctx, r) {
			return
		}
	}
	if !isConflict && applyPredToDomBounds(domLB, domUB, ctx, pred.Not()) {
		return
	}

	_, capUB := relaxedVarBounds(domLB, domUB, ctx, p.capacity)
	if capUB < 0 {
		return
	}
	n := len(p.state)
	ests := make([]int64, n)
	lsts := make([]int64, n)
	durs := make([]int64, n)
	dems := make([]int64, n)
	for i := range p.state {
		st := &p.state[i]
		ests[i], lsts[i] = relaxedVarBounds(domLB, domUB, ctx, st.start)
		durs[i] = int64(st.dur)
		dems[i], _ = relaxedVarBounds(domLB, domUB, ctx, st.demand)
		if dems[i] < 0 {
			dems[i] = 0
		}
		if durs[i] > 0 && dems[i] > capUB {
			return
		}
	}

	pts := make([]int64, 0, 4*n)
	for i := range n {
		if durs[i] > 0 && dems[i] > 0 {
			pts = append(pts, ests[i], lsts[i], ests[i]+durs[i], lsts[i]+durs[i])
		}
	}
	pts = overloadSortUnique(pts)
	if hasEnergeticOverload(pts, ests, lsts, durs, dems, capUB) {
		return
	}

	// Lifted explanations can witness an interior interval whose endpoints do
	// not appear in the relaxed bounds; scan all integer intervals on small spans.
	if len(pts) >= 2 && pts[len(pts)-1]-pts[0] <= 64 {
		lo, hi := pts[0], pts[len(pts)-1]
		for a := lo; a < hi; a++ {
			for b := a + 1; b <= hi; b++ {
				if intervalMinEnergy(a, b, ests, lsts, durs, dems) > capUB*(b-a) {
					return
				}
			}
		}
	}

	t.Fatalf("explanation not energetically self-supporting (isConflict=%v pred=%v reason=%v capUB=%d)",
		isConflict, pred, reason, capUB)
}

func hasEnergeticOverload(pts, ests, lsts, durs, dems []int64, capUB int64) bool {
	for _, a := range pts {
		for _, b := range pts {
			if b <= a {
				continue
			}
			if intervalMinEnergy(a, b, ests, lsts, durs, dems) > capUB*(b-a) {
				return true
			}
		}
	}
	return false
}

func intervalMinEnergy(a, b int64, ests, lsts, durs, dems []int64) int64 {
	var energy int64
	for i := range ests {
		if durs[i] <= 0 || dems[i] <= 0 {
			continue
		}
		m := min(overloadOverlap(ests[i], ests[i]+durs[i], a, b), overloadOverlap(lsts[i], lsts[i]+durs[i], a, b))
		energy += m * dems[i]
	}
	return energy
}

func overloadOverlap(s, e, a, b int64) int64 {
	lo := max(s, a)
	hi := min(e, b)
	if hi <= lo {
		return 0
	}
	return hi - lo
}

func overloadSortUnique(vals []int64) []int64 {
	if len(vals) <= 1 {
		return vals
	}
	slices.Sort(vals)
	w := 1
	for i := 1; i < len(vals); i++ {
		if vals[i] != vals[w-1] {
			vals[w] = vals[i]
			w++
		}
	}
	return vals[:w]
}

func buildOverloadBenchProp(n int, withMP bool) (*engine.Solver, *OverloadChecker) {
	rng := rand.New(rand.NewSource(int64(42 + n)))
	s := engine.NewSolver()
	tasks := make([]Task, n)
	for i := range n {
		dur := int32(6 + rng.Intn(4))
		dem := int32(1 + rng.Intn(2))
		lb := int32(i * 4)
		ub := lb + dur + 16
		if withMP && i%5 < 2 {
			ub = lb + dur - 2
		}
		tasks[i] = Task{Start: s.NewIntVar(lb, ub), Duration: dur, Demand: engine.ConstVar(dem)}
	}
	return s, NewOverloadChecker(tasks, engine.ConstVar(10))
}

func BenchmarkOverloadChecker(b *testing.B) {
	cases := []struct {
		name   string
		n      int
		withMP bool
	}{
		{"WithMP/n=15", 15, true},
		{"WithMP/n=30", 30, true},
		{"WithMP/n=60", 60, true},
		{"WithMP/n=120", 120, true},
		{"NoMP/n=15", 15, false},
		{"NoMP/n=30", 30, false},
		{"NoMP/n=60", 60, false},
		{"NoMP/n=120", 120, false},
	}
	for _, tc := range cases {
		b.Run(tc.name, func(b *testing.B) {
			s, prop := buildOverloadBenchProp(tc.n, tc.withMP)
			ran := false
			driver := &overloadDriverProp{inner: prop}
			driver.fn = func(ctx *engine.PropagationContext) bool {
				if !prop.Propagate(ctx) {
					return false
				}
				ran = true
				b.ResetTimer()
				for b.Loop() {
					prop.lastTrailLen = -1
					if !prop.Propagate(ctx) {
						b.Fatal("unexpected conflict during benchmark")
					}
				}
				return true
			}
			if err := s.AddPropagator(driver); err != nil {
				b.Fatal(err)
			}
			if !ran {
				b.Fatal("initial Propagate conflicted; benchmark did not execute")
			}
		})
	}
}

func FuzzOverloadChecker(f *testing.F) {
	f.Add([]byte{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16})
	f.Add([]byte{0, 1, 2, 3, 2, 1, 0, 3, 1, 2, 3, 0, 2, 2, 1, 1})
	f.Add([]byte{3, 0, 2, 1, 3, 1, 2, 0, 3, 2, 1, 0, 3, 3, 2, 2})
	f.Add([]byte{255, 128, 64, 32, 16, 8, 4, 2, 1, 0, 5, 10, 15, 20, 25, 30})
	f.Add([]byte{7, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73})
	f.Add([]byte("111201111912101021100"))

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) < 4 {
			return
		}
		pos := 0
		nextByte := func() int {
			if pos >= len(data) {
				return 0
			}
			v := int(data[pos])
			pos++
			return v
		}

		varDem := nextByte()%2 == 1
		n := 3 + nextByte()%2
		s := engine.NewSolver()

		type domSpec struct {
			lb, ub int32
		}
		var doms []domSpec
		capIdx := -1
		var capConst int32
		var capVar engine.IntVar
		if varDem {
			cLB := int32(1 + nextByte()%3)
			cUB := cLB + int32(nextByte()%3)
			capVar = s.NewIntVar(cLB, cUB)
			capIdx = len(doms)
			doms = append(doms, domSpec{lb: cLB, ub: cUB})
		} else {
			capConst = int32(1 + nextByte()%4)
			capVar = engine.ConstVar(capConst)
		}

		tasks := make([]Task, n)
		starts := make([]engine.IntVar, n)
		durs := make([]int32, n)
		dems := make([]engine.IntVar, n)
		startIdx := make([]int, n)
		demIdx := make([]int, n)
		demConst := make([]int32, n)
		for i := range n {
			lb := int32(-2 + nextByte()%5)
			ub := lb + int32(1+nextByte()%3)
			dur := int32(1 + nextByte()%4)
			st := s.NewIntVar(lb, ub)
			starts[i] = st
			durs[i] = dur
			startIdx[i] = len(doms)
			doms = append(doms, domSpec{lb: lb, ub: ub})
			demIdx[i] = -1
			if varDem && nextByte()%2 == 0 {
				dLB := int32(nextByte() % 2)
				dUB := dLB + int32(1+nextByte()%2)
				dv := s.NewIntVar(dLB, dUB)
				dems[i] = dv
				demIdx[i] = len(doms)
				doms = append(doms, domSpec{lb: dLB, ub: dUB})
			} else {
				dc := int32(1 + nextByte()%3)
				dems[i] = engine.ConstVar(dc)
				demConst[i] = dc
			}
			tasks[i] = Task{Start: st, Duration: dur, Demand: dems[i]}
		}

		if err := s.AddPropagator(NewTimeTableGHS(tasks, capVar)); err != nil {
			t.Fatal(err)
		}
		oc := NewOverloadChecker(tasks, capVar)
		oc.debug = overloadTestNewDebugChecker(t)
		if err := s.AddPropagator(oc); err != nil {
			t.Fatal(err)
		}

		bfSat := false
		vals := make([]int32, len(doms))
		candStarts := make([]int32, n)
		candDems := make([]int32, n)
		var findSat func(idx int)
		findSat = func(idx int) {
			if bfSat {
				return
			}
			if idx == len(doms) {
				cv := capConst
				if capIdx >= 0 {
					cv = vals[capIdx]
				}
				for i := range n {
					candStarts[i] = vals[startIdx[i]]
					if demIdx[i] >= 0 {
						candDems[i] = vals[demIdx[i]]
					} else {
						candDems[i] = demConst[i]
					}
				}
				if checkCumulativeSchedule(candStarts, durs, candDems, cv) {
					bfSat = true
				}
				return
			}
			d := doms[idx]
			for v := d.lb; v <= d.ub; v++ {
				vals[idx] = v
				findSat(idx + 1)
				if bfSat {
					return
				}
			}
		}
		findSat(0)

		st := s.Solve()
		want := engine.Unsatisfiable
		if bfSat {
			want = engine.Satisfiable
		}
		if st != want {
			t.Fatalf("solver=%v, brute-force=%v", st, want)
		}
		if bfSat {
			gotStarts := make([]int32, n)
			gotDems := make([]int32, n)
			for i := range n {
				gotStarts[i] = s.Value(starts[i])
				gotDems[i] = s.Value(dems[i])
			}
			if !checkCumulativeSchedule(gotStarts, durs, gotDems, s.Value(capVar)) {
				t.Fatalf("invalid schedule starts=%v durs=%v dems=%v cap=%d", gotStarts, durs, gotDems, s.Value(capVar))
			}
		}
	})
}
