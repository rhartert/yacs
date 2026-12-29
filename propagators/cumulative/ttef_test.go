package cumulative

import (
	"math"
	"math/rand"
	"testing"

	"github.com/rhartert/yacs/engine"
	"github.com/rhartert/yacs/propagators"
)

type ttefTestTaskSpec struct {
	startIdx int
	scale    int32
	offset   int32
	dur      int32
	demIdx   int
	demConst int32
}

type ttefTestDomainSpec struct {
	id engine.DomainID
	lb int32
	ub int32
}

type ttefTestOracle struct {
	t        *testing.T
	doms     []ttefTestDomainSpec
	tasks    []ttefTestTaskSpec
	capIdx   int
	capConst int32
	checks   int
}

func (o *ttefTestOracle) evalVar(vals []int32, idx int, scale, offset, constant int32) int32 {
	if idx < 0 {
		return constant
	}
	return vals[idx]*scale + offset
}

func (o *ttefTestOracle) isFeasible(vals []int32) bool {
	capVal := o.evalVar(vals, o.capIdx, 1, 0, o.capConst)
	if capVal < 0 {
		return false
	}
	minT, maxT := int32(0), int32(0)
	first := true
	for _, ts := range o.tasks {
		st := o.evalVar(vals, ts.startIdx, ts.scale, ts.offset, 0)
		dem := o.evalVar(vals, ts.demIdx, 1, 0, ts.demConst)
		if ts.dur == 0 || dem <= 0 {
			continue
		}
		if dem > capVal {
			return false
		}
		if first || st < minT {
			minT = st
		}
		if first || st+ts.dur > maxT {
			maxT = st + ts.dur
		}
		first = false
	}
	if first {
		return true
	}
	for tick := minT; tick < maxT; tick++ {
		var load int64
		for _, ts := range o.tasks {
			dem := o.evalVar(vals, ts.demIdx, 1, 0, ts.demConst)
			if ts.dur == 0 || dem <= 0 {
				continue
			}
			st := o.evalVar(vals, ts.startIdx, ts.scale, ts.offset, 0)
			if st <= tick && tick < st+ts.dur {
				load += int64(dem)
				if load > int64(capVal) {
					return false
				}
			}
		}
	}
	return true
}

func (o *ttefTestOracle) predHolds(vals []int32, pred engine.Predicate) bool {
	if pred.IsTrueConst() {
		return true
	}
	if pred.IsFalseConst() {
		return false
	}
	var v int32
	found := false
	for i, d := range o.doms {
		if d.id == pred.Domain() {
			v = vals[i]
			found = true
			break
		}
	}
	if !found {
		o.t.Fatalf("unknown domain id %v in predicate %v", pred.Domain(), pred)
	}
	switch pred.Kind() {
	case engine.PredGE:
		return v >= pred.Value()
	case engine.PredLE:
		return v <= pred.Value()
	case engine.PredEQ:
		return v == pred.Value()
	case engine.PredNE:
		return v != pred.Value()
	default:
		o.t.Fatalf("unexpected predicate kind %v", pred.Kind())
		return false
	}
}

func (o *ttefTestOracle) checkExplanation(reason []engine.Predicate, concl engine.Predicate, hasConcl bool) {
	o.checks++
	lbs := make([]int32, len(o.doms))
	ubs := make([]int32, len(o.doms))
	for i, d := range o.doms {
		lbs[i] = d.lb
		ubs[i] = d.ub
	}
	vals := make([]int32, len(o.doms))
	var dfs func(idx int)
	dfs = func(idx int) {
		if idx == len(o.doms) {
			for _, r := range reason {
				if !o.predHolds(vals, r) {
					return
				}
			}
			if !o.isFeasible(vals) {
				return
			}
			if !hasConcl {
				o.t.Fatalf("unsound conflict reason %v: feasible witness vals=%v", reason, vals)
			}
			if !o.predHolds(vals, concl) {
				o.t.Fatalf("unsound post reason %v => %v: feasible witness vals=%v", reason, concl, vals)
			}
			return
		}
		for v := lbs[idx]; v <= ubs[idx]; v++ {
			vals[idx] = v
			dfs(idx + 1)
		}
	}
	dfs(0)
}

func (o *ttefTestOracle) attach(p *TimeTableEdgeFinding) {
	p.debug = &ttefDebug{
		checkPost: func(_ *TimeTableEdgeFinding, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
			for _, r := range reason {
				if !ctx.IsTrue(r) {
					o.t.Fatalf("post reason predicate %v is not currently true (pred=%v)", r, pred)
				}
			}
			o.checkExplanation(reason, pred, true)
		},
		checkConflict: func(_ *TimeTableEdgeFinding, ctx *engine.PropagationContext, reason []engine.Predicate) {
			for _, r := range reason {
				if !ctx.IsTrue(r) {
					o.t.Fatalf("conflict reason predicate %v is not currently true", r)
				}
			}
			o.checkExplanation(reason, engine.FalsePredicate, false)
		},
	}
}

func ttefTestCheckSchedule(t *testing.T, starts, durs, dems []int32, capVal int32) {
	t.Helper()
	if capVal < 0 {
		t.Fatalf("negative capacity %d", capVal)
	}
	if len(starts) == 0 {
		return
	}
	minT, maxT := starts[0], starts[0]+durs[0]
	for i := range starts {
		if durs[i] == 0 || dems[i] <= 0 {
			continue
		}
		if dems[i] > capVal {
			t.Fatalf("task %d demand %d > capacity %d", i, dems[i], capVal)
		}
		if starts[i] < minT {
			minT = starts[i]
		}
		if starts[i]+durs[i] > maxT {
			maxT = starts[i] + durs[i]
		}
	}
	for tick := minT; tick < maxT; tick++ {
		var load int64
		for i := range starts {
			if durs[i] == 0 || dems[i] <= 0 {
				continue
			}
			if starts[i] <= tick && tick < starts[i]+durs[i] {
				load += int64(dems[i])
			}
		}
		if load > int64(capVal) {
			t.Fatalf("overload at tick %d: load %d > capacity %d", tick, load, capVal)
		}
	}
}

func TestTimeTableEdgeFindingDirectFiltering(t *testing.T) {
	t.Run("negative duration returns Init error and priority is PriorityGlobal+1", func(t *testing.T) {
		s := engine.NewSolver()
		x := s.NewIntVar(0, 5)
		p := NewTimeTableEdgeFinding([]Task{
			{Start: x, Duration: -1, Demand: engine.ConstVar(1)},
		}, engine.ConstVar(2))
		if p.Priority() != engine.PriorityGlobal+1 {
			t.Fatalf("Priority()=%d, want %d", p.Priority(), engine.PriorityGlobal+1)
		}
		if err := s.AddPropagator(p); err == nil {
			t.Fatal("expected error for negative task duration, got nil")
		}
	})

	t.Run("zero duration and zero demand tasks are inert", func(t *testing.T) {
		s := engine.NewSolver()
		a := s.NewIntVar(0, 0)
		b := s.NewIntVar(0, 0)
		c := s.NewIntVar(0, 0)
		err := s.AddPropagator(NewTimeTableEdgeFinding([]Task{
			{Start: a, Duration: 0, Demand: engine.ConstVar(10)},
			{Start: b, Duration: 5, Demand: engine.ConstVar(0)},
			{Start: c, Duration: 5, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(2)))
		if err != nil {
			t.Fatal(err)
		}
		if st := s.Solve(); st != engine.Satisfiable {
			t.Fatalf("status=%v, want Satisfiable", st)
		}
	})

	t.Run("negative capacity enforced to >= 0", func(t *testing.T) {
		s := engine.NewSolver()
		capVar := s.NewIntVar(-3, 2)
		if err := s.AddPropagator(NewTimeTableEdgeFinding(nil, capVar)); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{capVar.LE(-1)}); st != engine.Unsatisfiable {
			t.Fatalf("cap<=-1 status=%v, want Unsatisfiable", st)
		}
		if st := s.Minimize(capVar, nil); st != engine.Satisfiable || s.Value(capVar) != 0 {
			t.Fatalf("min(cap)=(%v, %d), want (Satisfiable, 0)", st, s.Value(capVar))
		}
	})

	t.Run("classic Vilim edge-finding LB and UB pushes without mandatory parts", func(t *testing.T) {
		// Capacity = 3. Window [0, 6) has capacity energy 18.
		// Tasks A, B: start in [0, 2], dur 4, dem 2 -> energy 8 each (16 total, no MP!).
		// Task C: start in [0, 6], dur 3, dem 1 -> cannot start before 4:
		//   avail = 18 - 16 = 2, maxTotalFit = 2/1 = 2, newEst = 6 - 2 = 4.
		s := engine.NewSolver()
		a := s.NewIntVar(0, 2)
		b := s.NewIntVar(0, 2)
		c := s.NewIntVar(0, 6)
		p := NewTimeTableEdgeFinding([]Task{
			{Start: a, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: b, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: c, Duration: 3, Demand: engine.ConstVar(1)},
		}, engine.ConstVar(3))
		if err := s.AddPropagator(p); err != nil {
			t.Fatal(err)
		}
		// Must deduce c >= 4 purely by propagation (0 decisions).
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{c.LE(3)}); st != engine.Unsatisfiable {
			t.Fatalf("c<=3 status=%v, want Unsatisfiable", st)
		}
		if dec := s.Statistics().Decisions; dec != 0 {
			t.Fatalf("expected 0 decisions for LB edge-finding, got %d", dec)
		}

		// Mirrored UB case: shift window to [0, 6) with C starting in [-3, 3] (dur 3, dem 1).
		// C must finish by 2 => start <= -1 (0 decisions).
		sUB := engine.NewSolver()
		au := sUB.NewIntVar(0, 2)
		bu := sUB.NewIntVar(0, 2)
		cu := sUB.NewIntVar(-3, 3)
		pUB := NewTimeTableEdgeFinding([]Task{
			{Start: au, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: bu, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: cu, Duration: 3, Demand: engine.ConstVar(1)},
		}, engine.ConstVar(3))
		if err := sUB.AddPropagator(pUB); err != nil {
			t.Fatal(err)
		}
		if st, _ := sUB.SolveWithAssumptions([]engine.Predicate{cu.GE(0)}); st != engine.Unsatisfiable {
			t.Fatalf("cu>=0 status=%v, want Unsatisfiable", st)
		}
		if dec := sUB.Statistics().Decisions; dec != 0 {
			t.Fatalf("expected 0 decisions for UB edge-finding, got %d", dec)
		}
	})

	t.Run("inside-tasks overload conflict with maxTask==-1", func(t *testing.T) {
		// All tasks strictly inside [0, 5), cap=3 => window energy 15.
		// A: [0,3], dur 2, dem 2 (E=4). B: [0,3], dur 2, dem 2 (E=4).
		// C: [0,3], dur 2, dem 2 (E=4). D: [0,3], dur 2, dem 2 (E=4). Total E=16 > 15!
		s := engine.NewSolver()
		tasks := make([]Task, 4)
		for i := range tasks {
			tasks[i] = Task{Start: s.NewIntVar(0, 3), Duration: 2, Demand: engine.ConstVar(2)}
		}
		if err := s.AddPropagator(NewTimeTableEdgeFinding(tasks, engine.ConstVar(3))); err != nil {
			t.Fatal(err)
		}
		if st := s.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("status=%v, want Unsatisfiable", st)
		}
		if dec := s.Statistics().Decisions; dec != 0 {
			t.Fatalf("expected 0 decisions for overload conflict, got %d", dec)
		}
	})

	t.Run("partial-free-energy push with mandatory part and secondary endMin push", func(t *testing.T) {
		// Window [0, 6), cap = 4 => capEnergy = 24.
		// A: start in [0, 1], dur 5, dem 3 => MP [1, 5) (12), free 1 (3), total 15.
		// B: start in [0, 2], dur 4, dem 1 => MP [2, 4) (2), free 2 (2), total 4.
		// C: start in [0, 4], dur 4, dem 2 => partial: wEct=4 <= 6, wLct=8 > 6,
		//    minOv = 6-4 = 2 (E=4), leftOv = 4 (E=8), extra = 4.
		// totalAll = 15 + 4 + 4 = 23 <= 24 (avail = 1).
		// maxTask = C: otherAvail = 1 + 4 = 5, maxTotalFit = 5/2 = 2.
		// newWEst = 6 - 2 = 4 (also >= endMin - dur = 7 - 4 = 3!).
		s := engine.NewSolver()
		a := s.NewIntVar(0, 1)
		b := s.NewIntVar(0, 2)
		c := s.NewIntVar(0, 4)
		p := NewTimeTableEdgeFinding([]Task{
			{Start: a, Duration: 5, Demand: engine.ConstVar(3)},
			{Start: b, Duration: 4, Demand: engine.ConstVar(1)},
			{Start: c, Duration: 4, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(4))
		if err := s.AddPropagator(p); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{c.LE(3)}); st != engine.Unsatisfiable {
			t.Fatalf("c<=3 status=%v, want Unsatisfiable", st)
		}
		if dec := s.Statistics().Decisions; dec != 0 {
			t.Fatalf("expected 0 decisions, got %d", dec)
		}
	})

	t.Run("fixed task inside window and duplicate windowMin batching", func(t *testing.T) {
		// Window [0, 6), cap = 3 => capEnergy = 18.
		// F: fixed [1, 4), dem 2 => E=6 (freeEnergy == 0, inside window!).
		// A: [0, 2], dur 4, dem 2 => E=8 (shares windowMin=0).
		// B: [0, 2], dur 4, dem 1 => E=4 (shares windowMin=0).
		// C: [0, 6], dur 2, dem 1 => avail = 18 - 18 = 0, pushed to >= 6!
		s := engine.NewSolver()
		f := s.NewIntVar(1, 1)
		a := s.NewIntVar(0, 2)
		b := s.NewIntVar(0, 2)
		c := s.NewIntVar(0, 6)
		p := NewTimeTableEdgeFinding([]Task{
			{Start: f, Duration: 3, Demand: engine.ConstVar(2)},
			{Start: a, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: b, Duration: 4, Demand: engine.ConstVar(1)},
			{Start: c, Duration: 2, Demand: engine.ConstVar(1)},
		}, engine.ConstVar(3))
		if err := s.AddPropagator(p); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{c.LE(5)}); st != engine.Unsatisfiable {
			t.Fatalf("c<=5 status=%v, want Unsatisfiable", st)
		}
		if dec := s.Statistics().Decisions; dec != 0 {
			t.Fatalf("expected 0 decisions, got %d", dec)
		}
	})

	t.Run("excess-based minimization omits irrelevant low-energy task", func(t *testing.T) {
		// Window [0, 6), capVar in [3, 10] assumed <= 3 => capEnergy = 18.
		// Four core tasks (no mandatory parts), init [-5, 10], assumed [0, 3], dur 3, dem 2 => E=6 each (24 total).
		// Irrelevant low-energy task X, init [-5, 10], assumed [0, 4], dur 2, dem 2 => E=4.
		// Posting capVar <= 3 last guarantees all 5 tasks are active when the conflict fires:
		// total = 28, excess = 10, slack = 9 >= 4 => X is omitted; none of core (6 each) can be omitted (slack 5 < 6).
		s := engine.NewSolver()
		capVar := s.NewIntVar(3, 10)
		core := make([]engine.IntVar, 4)
		tasks := make([]Task, 0, 5)
		for i := range core {
			core[i] = s.NewIntVar(-5, 10)
			tasks = append(tasks, Task{Start: core[i], Duration: 3, Demand: engine.ConstVar(2)})
		}
		x := s.NewIntVar(-5, 10)
		tasks = append(tasks, Task{Start: x, Duration: 2, Demand: engine.ConstVar(2)})
		p := NewTimeTableEdgeFinding(tasks, capVar)

		var sawConflict bool
		var omittedX bool
		p.debug = &ttefDebug{
			checkConflict: func(_ *TimeTableEdgeFinding, _ *engine.PropagationContext, reason []engine.Predicate) {
				sawConflict = true
				hasX := false
				for _, r := range reason {
					if r.Domain() == x.ID {
						hasX = true
					}
				}
				if !hasX {
					omittedX = true
				}
			},
		}
		if err := s.AddPropagator(p); err != nil {
			t.Fatal(err)
		}
		assumps := make([]engine.Predicate, 0, 11)
		assumps = append(assumps, x.GE(0), x.LE(4))
		for _, v := range core {
			assumps = append(assumps, v.GE(0), v.LE(3))
		}
		assumps = append(assumps, capVar.LE(3))
		st, _ := s.SolveWithAssumptions(assumps)
		if st != engine.Unsatisfiable {
			t.Fatalf("status=%v, want Unsatisfiable", st)
		}
		if !sawConflict {
			t.Fatal("expected conflict hook to run")
		}
		if !omittedX {
			t.Fatal("expected irrelevant low-energy task x to be omitted from conflict reason")
		}
	})

	t.Run("exact endMin push and variable demand lifting", func(t *testing.T) {
		// Window [0, 6), cap = 3 => capEnergy = 18.
		// A: [0, 2], dur 4, dem 2 (E=8). B: [0, 3], dur 3, dem 1 (E=3). total=11, avail=7.
		// C: [2, 6], dur 4, dem 2 (wEct=6 <= 6, wLct=10 > 6). maxTotalFit = 7/2 = 3 => start >= 3 (end >= 7).
		s := engine.NewSolver()
		a := s.NewIntVar(0, 2)
		b := s.NewIntVar(0, 3)
		c := s.NewIntVar(2, 6)
		if err := s.AddPropagator(NewTimeTableEdgeFinding([]Task{
			{Start: a, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: b, Duration: 3, Demand: engine.ConstVar(1)},
			{Start: c, Duration: 4, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(3))); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{c.LE(2)}); st != engine.Unsatisfiable {
			t.Fatalf("c<=2 status=%v, want Unsatisfiable", st)
		}
		if dec := s.Statistics().Decisions; dec != 0 {
			t.Fatalf("expected 0 decisions for endMin push, got %d", dec)
		}

		// Variable demand lifting: A has dem in [1, 5], assumed >= 5 (E=20), B has dem=4 (E=16).
		// Window [0, 6), cap=5 (capEnergy=30, so neither task violates single-task demand).
		// Total=36, excess=6, slack=5 => dem_A relaxed by 5/4=1 to >= 4 (16+16=32 > 30).
		sD := engine.NewSolver()
		sa := sD.NewIntVar(0, 2)
		sb := sD.NewIntVar(0, 2)
		demA := sD.NewIntVar(1, 5)
		pD := NewTimeTableEdgeFinding([]Task{
			{Start: sa, Duration: 4, Demand: demA},
			{Start: sb, Duration: 4, Demand: engine.ConstVar(4)},
		}, engine.ConstVar(5))
		var liftedDemA int32
		pD.debug = &ttefDebug{
			checkConflict: func(_ *TimeTableEdgeFinding, _ *engine.PropagationContext, reason []engine.Predicate) {
				for _, r := range reason {
					if r.Domain() == demA.ID && r.Kind() == engine.PredGE {
						liftedDemA = r.Value()
					}
				}
			},
		}
		if err := sD.AddPropagator(pD); err != nil {
			t.Fatal(err)
		}
		if st, _ := sD.SolveWithAssumptions([]engine.Predicate{demA.GE(5)}); st != engine.Unsatisfiable {
			t.Fatalf("demA>=5 status=%v, want Unsatisfiable", st)
		}
		if liftedDemA != 4 {
			t.Fatalf("expected lifted demA>=4 in conflict reason, got %d", liftedDemA)
		}
	})

	t.Run("negative coordinates spanning zero", func(t *testing.T) {
		s := engine.NewSolver()
		a := s.NewIntVar(-4, -2) // dur 4 => lct 2
		b := s.NewIntVar(-4, -2) // dur 4 => lct 2
		c := s.NewIntVar(-4, 2)  // dur 3, dem 1 -> pushed to >= 0
		if err := s.AddPropagator(NewTimeTableEdgeFinding([]Task{
			{Start: a, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: b, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: c, Duration: 3, Demand: engine.ConstVar(1)},
		}, engine.ConstVar(3))); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{c.LE(-1)}); st != engine.Unsatisfiable {
			t.Fatalf("c<=-1 status=%v, want Unsatisfiable", st)
		}
		if dec := s.Statistics().Decisions; dec != 0 {
			t.Fatalf("expected 0 decisions, got %d", dec)
		}
	})

	t.Run("single-task demand conflict and capacity tightening", func(t *testing.T) {
		s := engine.NewSolver()
		st := s.NewIntVar(0, 4)
		dem := s.NewIntVar(0, 5)
		capVar := s.NewIntVar(0, 5)
		if err := s.AddPropagator(NewTimeTableEdgeFinding([]Task{
			{Start: st, Duration: 2, Demand: dem},
		}, capVar)); err != nil {
			t.Fatal(err)
		}
		if res, _ := s.SolveWithAssumptions([]engine.Predicate{dem.GE(4), capVar.LE(3)}); res != engine.Unsatisfiable {
			t.Fatalf("dem>=4 & cap<=3 status=%v, want Unsatisfiable", res)
		}
		if res := s.Minimize(capVar, nil); res != engine.Satisfiable || s.Value(capVar) != 0 {
			t.Fatalf("min(cap)=(%v, %d), want (Satisfiable, 0)", res, s.Value(capVar))
		}
	})
}

func TestTimeTableEdgeFindingBruteForceSoundnessAndExplanations(t *testing.T) {
	rng := rand.New(rand.NewSource(42))

	for trial := range 25 {
		variableDem := trial%2 == 1
		n := 3 + rng.Intn(2) // 3 or 4 tasks keeps brute-force oracle instant
		s := engine.NewSolver()
		oracle := &ttefTestOracle{t: t, capIdx: -1}

		var capVar engine.IntVar
		if variableDem {
			capLB := int32(2 + rng.Intn(2))
			capUB := capLB + int32(1+rng.Intn(2))
			capVar = s.NewIntVar(capLB, capUB)
			oracle.capIdx = len(oracle.doms)
			oracle.doms = append(oracle.doms, ttefTestDomainSpec{id: capVar.ID, lb: capLB, ub: capUB})
		} else {
			c := int32(2 + rng.Intn(3))
			capVar = engine.ConstVar(c)
			oracle.capConst = c
		}

		tasks := make([]Task, n)
		starts := make([]engine.IntVar, n)
		durs := make([]int32, n)
		dems := make([]engine.IntVar, n)
		for i := range n {
			lb := int32(-2 + rng.Intn(4))
			width := int32(1 + rng.Intn(4))
			ub := lb + width
			st := s.NewIntVar(lb, ub)
			dur := int32(1 + rng.Intn(4))
			starts[i] = st
			durs[i] = dur
			sIdx := len(oracle.doms)
			oracle.doms = append(oracle.doms, ttefTestDomainSpec{id: st.ID, lb: lb, ub: ub})

			spec := ttefTestTaskSpec{startIdx: sIdx, scale: 1, offset: 0, dur: dur, demIdx: -1}
			if variableDem && rng.Intn(2) == 0 {
				dLB := int32(rng.Intn(2))
				dUB := dLB + int32(1+rng.Intn(2))
				dv := s.NewIntVar(dLB, dUB)
				dems[i] = dv
				spec.demIdx = len(oracle.doms)
				spec.demConst = 0
				oracle.doms = append(oracle.doms, ttefTestDomainSpec{id: dv.ID, lb: dLB, ub: dUB})
			} else {
				dc := int32(1 + rng.Intn(3))
				dems[i] = engine.ConstVar(dc)
				spec.demConst = dc
			}
			oracle.tasks = append(oracle.tasks, spec)
			tasks[i] = Task{Start: st, Duration: dur, Demand: dems[i]}
		}

		prop := NewTimeTableEdgeFinding(tasks, capVar)
		oracle.attach(prop)
		if err := s.AddPropagator(NewTimeTableGHS(tasks, capVar)); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}

		// Compare solver satisfiability with brute-force oracle.
		bfSat := false
		vals := make([]int32, len(oracle.doms))
		var findSat func(idx int)
		findSat = func(idx int) {
			if bfSat {
				return
			}
			if idx == len(oracle.doms) {
				if oracle.isFeasible(vals) {
					bfSat = true
				}
				return
			}
			d := oracle.doms[idx]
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
			t.Fatalf("trial %d (varDem=%v): solver=%v, brute-force=%v", trial, variableDem, st, want)
		}
		if bfSat {
			gotStarts := make([]int32, n)
			gotDems := make([]int32, n)
			for i := range n {
				gotStarts[i] = s.Value(starts[i])
				gotDems[i] = s.Value(dems[i])
			}
			ttefTestCheckSchedule(t, gotStarts, durs, gotDems, s.Value(capVar))
		}
	}
}

func TestTimeTableEdgeFindingSharedAndAffineStarts(t *testing.T) {
	t.Run("shared start variable and affine negative scale views", func(t *testing.T) {
		s := engine.NewSolver()
		u0 := s.NewIntVar(0, 3)
		u1 := s.NewIntVar(0, 2)
		u2 := s.NewIntVar(1, 3)
		capVar := s.NewIntVar(2, 4)

		oracle := &ttefTestOracle{
			t: t,
			doms: []ttefTestDomainSpec{
				{id: u0.ID, lb: 0, ub: 3},
				{id: u1.ID, lb: 0, ub: 2},
				{id: u2.ID, lb: 1, ub: 3},
				{id: capVar.ID, lb: 2, ub: 4},
			},
			tasks: []ttefTestTaskSpec{
				{startIdx: 0, scale: 1, offset: 0, dur: 3, demIdx: -1, demConst: 2},
				{startIdx: 0, scale: 1, offset: 2, dur: 3, demIdx: -1, demConst: 2}, // shares u0!
				{startIdx: 1, scale: -2, offset: 4, dur: 4, demIdx: -1, demConst: 2},
				{startIdx: 2, scale: 2, offset: -2, dur: 3, demIdx: -1, demConst: 2},
			},
			capIdx: 3,
		}
		tasks := []Task{
			{Start: u0, Duration: 3, Demand: engine.ConstVar(2)},
			{Start: u0.OffsetBy(2), Duration: 3, Demand: engine.ConstVar(2)},
			{Start: u1.ScaleBy(-2).OffsetBy(4), Duration: 4, Demand: engine.ConstVar(2)},
			{Start: u2.ScaleBy(2).OffsetBy(-2), Duration: 3, Demand: engine.ConstVar(2)},
		}
		prop := NewTimeTableEdgeFinding(tasks, capVar)
		oracle.attach(prop)
		if err := s.AddPropagator(NewTimeTableGHS(tasks, capVar)); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{capVar.LE(3)}); st != engine.Unsatisfiable {
			t.Fatalf("cap<=3 status=%v, want Unsatisfiable", st)
		}
		if st := s.Minimize(capVar, nil); st != engine.Satisfiable {
			t.Fatalf("status=%v, want Satisfiable", st)
		}
		gotStarts := []int32{
			s.Value(tasks[0].Start),
			s.Value(tasks[1].Start),
			s.Value(tasks[2].Start),
			s.Value(tasks[3].Start),
		}
		ttefTestCheckSchedule(t, gotStarts, []int32{3, 3, 4, 3}, []int32{2, 2, 2, 2}, s.Value(capVar))
		if oracle.checks == 0 {
			t.Fatal("expected explanation checks to run on shared/affine test")
		}
	})

	t.Run("backtrack and restart stress matches brute force count", func(t *testing.T) {
		// Small instance with forced branching + conflict learning + restarts.
		s := engine.NewSolver(engine.Options{InitialRestartConflicts: 2, RestartConflictsInc: 0})
		starts := []engine.IntVar{
			s.NewIntVar(0, 6),
			s.NewIntVar(0, 6),
			s.NewIntVar(0, 6),
			s.NewIntVar(0, 6),
		}
		durs := []int32{3, 3, 2, 2}
		dems := []int32{2, 2, 2, 1}
		tasks := make([]Task, 4)
		for i := range 4 {
			tasks[i] = Task{Start: starts[i], Duration: durs[i], Demand: engine.ConstVar(dems[i])}
		}
		if err := s.AddPropagator(NewTimeTableEdgeFinding(tasks, engine.ConstVar(3))); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(3))); err != nil {
			t.Fatal(err)
		}
		// Require starts[0] + 3 <= starts[1] and starts[2] + 2 <= starts[3].
		if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[0], starts[1].Negate()}, -3)); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[2], starts[3].Negate()}, -2)); err != nil {
			t.Fatal(err)
		}
		makespan := s.NewIntVar(0, 12)
		for i := range 4 {
			if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[i], makespan.Negate()}, -durs[i])); err != nil {
				t.Fatal(err)
			}
		}
		if st := s.Minimize(makespan, nil); st != engine.Satisfiable {
			t.Fatalf("status=%v, want Satisfiable", st)
		}
		gotStarts := make([]int32, 4)
		for i := range 4 {
			gotStarts[i] = s.Value(starts[i])
		}
		ttefTestCheckSchedule(t, gotStarts, durs, dems, 3)
		// Total energy = 18; tasks 0, 1, 2 each have dem=2 (> cap/2) so they are
		// pairwise disjoint with total duration 3+3+2=8.
		if got := s.Value(makespan); got != 8 {
			t.Fatalf("makespan=%d, want exact optimum 8", got)
		}
	})
}

func TestTimeTableEdgeFindingMiniRCPSP(t *testing.T) {
	// 6-task RCPSP with precedence chain and capacity 4.
	durs := []int32{3, 4, 2, 3, 2, 3}
	dems := []int32{2, 2, 3, 2, 2, 1}
	capVal := int32(4)
	precs := [][2]int{{0, 3}, {1, 4}, {2, 5}, {0, 2}}

	solve := func(withTTEF, useCPIP bool) (int32, uint64) {
		s := engine.NewSolver(engine.Options{UseCPIP: useCPIP})
		starts := make([]engine.IntVar, len(durs))
		tasks := make([]Task, len(durs))
		makespan := s.NewIntVar(0, 25)
		for i := range durs {
			starts[i] = s.NewIntVar(0, 20)
			tasks[i] = Task{Start: starts[i], Duration: durs[i], Demand: engine.ConstVar(dems[i])}
			if err := s.AddPropagator(propagators.NewLinearLE(
				[]engine.IntVar{starts[i], makespan.Negate()}, -durs[i],
			)); err != nil {
				t.Fatal(err)
			}
		}
		for _, pr := range precs {
			u, v := pr[0], pr[1]
			if err := s.AddPropagator(propagators.NewLinearLE(
				[]engine.IntVar{starts[u], starts[v].Negate()}, -durs[u],
			)); err != nil {
				t.Fatal(err)
			}
		}
		if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(capVal))); err != nil {
			t.Fatal(err)
		}
		if withTTEF {
			if err := s.AddPropagator(NewTimeTableEdgeFinding(tasks, engine.ConstVar(capVal))); err != nil {
				t.Fatal(err)
			}
		}
		if st := s.Minimize(makespan, nil); st != engine.Satisfiable {
			t.Fatalf("withTTEF=%v useCPIP=%v status=%v, want Satisfiable", withTTEF, useCPIP, st)
		}
		got := make([]int32, len(durs))
		for i := range durs {
			got[i] = s.Value(starts[i])
		}
		ttefTestCheckSchedule(t, got, durs, dems, capVal)
		for _, pr := range precs {
			if got[pr[0]]+durs[pr[0]] > got[pr[1]] {
				t.Fatalf("precedence %v violated: %d+%d > %d", pr, got[pr[0]], durs[pr[0]], got[pr[1]])
			}
		}
		return s.Value(makespan), s.Statistics().Decisions
	}

	optBase, _ := solve(false, true)
	optTTEFCPIP, _ := solve(true, true)
	optTTEF1UIP, _ := solve(true, false)
	if optTTEFCPIP != optBase {
		t.Fatalf("makespan mismatch (CPIP): withTTEF=%d, base=%d", optTTEFCPIP, optBase)
	}
	if optTTEF1UIP != optBase {
		t.Fatalf("makespan mismatch (1UIP): withTTEF=%d, base=%d", optTTEF1UIP, optBase)
	}
}

func ttefNaiveCheckPass(est, lst, dur, dem []int64, capUB int64) (overload bool, pushTask int, pushLB int64) {
	n := len(dur)
	freeE := make([]int64, n)
	hasMP := make([]bool, n)
	for i := range n {
		if dur[i] <= 0 || dem[i] <= 0 {
			continue
		}
		if lst[i] < est[i]+dur[i] {
			hasMP[i] = true
			freeE[i] = (lst[i] - est[i]) * dem[i]
		} else {
			freeE[i] = dur[i] * dem[i]
		}
	}
	for u := range n {
		if dem[u] <= 0 || freeE[u] == 0 {
			continue
		}
		a := est[u]
		for v := range n {
			if dem[v] <= 0 || freeE[v] == 0 {
				continue
			}
			b := lst[v] + dur[v]
			if a >= b {
				continue
			}
			winLen := b - a
			if capUB > 0 && winLen > math.MaxInt64/capUB {
				continue
			}
			winE := capUB * winLen
			var mpE, winFreeE int64
			for j := range n {
				if dur[j] <= 0 || dem[j] <= 0 {
					continue
				}
				if hasMP[j] {
					lo := max(a, lst[j])
					hi := min(b, est[j]+dur[j])
					if hi > lo {
						mpE += (hi - lo) * dem[j]
					}
				}
				if freeE[j] == 0 || est[j] < a {
					continue
				}
				if lst[j]+dur[j] <= b {
					winFreeE += freeE[j]
					continue
				}
				if lst[j] < b {
					minOv := b - lst[j]
					mpInWin := int64(0)
					if hasMP[j] {
						mpEnd := min(est[j]+dur[j], b)
						if mpEnd > lst[j] {
							mpInWin = mpEnd - lst[j]
						}
					}
					if freeDurInWin := minOv - mpInWin; freeDurInWin > 0 {
						winFreeE += freeDurInWin * dem[j]
					}
				}
			}
			total := mpE + winFreeE
			if total > winE {
				return true, -1, 0
			}
			avail := winE - total
			for i := range n {
				if dem[i] <= 0 || freeE[i] == 0 || est[i] < a || lst[i]+dur[i] <= b {
					continue
				}
				var minOv int64
				if lst[i] < b {
					minOv = b - lst[i]
				}
				leftOv := min(dur[i], b-est[i])
				if leftOv <= minOv {
					continue
				}
				otherAvail := avail + minOv*dem[i]
				maxFit := otherAvail / dem[i]
				if maxFit < leftOv {
					return false, i, b - maxFit
				}
			}
		}
	}
	return false, -1, 0
}

func TestTimeTableEdgeFindingCompletenessAgainstNaiveSpec(t *testing.T) {
	rng := rand.New(rand.NewSource(2027))
	var totalPosts, totalConflicts, totalFixpoints int

	for trial := range 200 {
		withMP := trial%2 == 0
		n := 3 + rng.Intn(8)
		s := engine.NewSolver()
		var capVar engine.IntVar
		if rng.Intn(3) == 0 {
			capLB := int32(2 + rng.Intn(4))
			capUB := capLB + int32(rng.Intn(4))
			capVar = s.NewIntVar(capLB, capUB)
		} else {
			capVar = engine.ConstVar(int32(2 + rng.Intn(5)))
		}
		tasks := make([]Task, n)
		for i := range n {
			dur := int32(1 + rng.Intn(6))
			lb := int32(-4 + rng.Intn(10))
			slack := dur + int32(rng.Intn(7))
			if withMP && i%2 == 0 {
				slack = int32(rng.Intn(int(dur) + 2))
			}
			ub := lb + slack
			var dem engine.IntVar
			if rng.Intn(3) == 0 {
				dLB := int32(rng.Intn(3))
				dUB := dLB + int32(1+rng.Intn(3))
				dem = s.NewIntVar(dLB, dUB)
			} else {
				dem = engine.ConstVar(int32(1 + rng.Intn(4)))
			}
			tasks[i] = Task{Start: s.NewIntVar(lb, ub), Duration: dur, Demand: dem}
		}

		prop := NewTimeTableEdgeFinding(tasks, capVar)
		prop.debug = &ttefDebug{
			checkPost: func(_ *TimeTableEdgeFinding, _ *engine.PropagationContext, _ engine.Predicate, _ []engine.Predicate) {
				totalPosts++
			},
			checkConflict: func(_ *TimeTableEdgeFinding, _ *engine.PropagationContext, _ []engine.Predicate) {
				totalConflicts++
			},
		}
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}

		observer := &ttefTestDriverProp{inner: prop}
		observer.fn = func(ctx *engine.PropagationContext) bool {
			totalFixpoints++
			capUB := int64(ctx.UpperBound(capVar))
			fEst := make([]int64, n)
			fLst := make([]int64, n)
			mEst := make([]int64, n)
			mLst := make([]int64, n)
			dur := make([]int64, n)
			dem := make([]int64, n)
			for i, task := range tasks {
				lb := int64(ctx.LowerBound(task.Start))
				ub := int64(ctx.UpperBound(task.Start))
				d := int64(task.Duration)
				fEst[i], fLst[i] = lb, ub
				mEst[i], mLst[i] = -ub-d, -lb-d
				dur[i] = d
				dem[i] = max(0, int64(ctx.LowerBound(task.Demand)))
			}
			if ov, pt, plb := ttefNaiveCheckPass(fEst, fLst, dur, dem, capUB); ov || pt != -1 {
				t.Fatalf("trial %d forward miss: ov=%v pushTask=%d pushLB=%d (curLB=%d)", trial, ov, pt, plb, fEst[max(0, pt)])
			}
			if ov, pt, plb := ttefNaiveCheckPass(mEst, mLst, dur, dem, capUB); ov || pt != -1 {
				t.Fatalf("trial %d mirrored miss: ov=%v pushTask=%d pushLB=%d (curLB=%d)", trial, ov, pt, plb, mEst[max(0, pt)])
			}
			return true
		}
		if err := s.AddPropagator(observer); err != nil {
			t.Fatal(err)
		}
	}
	if totalPosts == 0 || totalConflicts == 0 || totalFixpoints == 0 {
		t.Fatalf("non-vacuous coverage failed: posts=%d conflicts=%d fixpoints=%d", totalPosts, totalConflicts, totalFixpoints)
	}
}

func TestTimeTableEdgeFindingLargeNAndOverflowGuard(t *testing.T) {
	t.Run("n=40 excess minimization exercises slices.SortFunc fallback", func(t *testing.T) {
		// Window [0, 4), capVar in [35, 50] assumed <= 35 => windowEnergy = 140.
		// 39 core tasks (dur 2, dem 2 => E=4 each, 156 total) + 1 low-energy task x (dur 1, dem 1 => E=1).
		// total = 157, excess = 17, slack = 16 >= 1 => x must be omitted while len(contribs) = 40 > 32.
		s := engine.NewSolver()
		capVar := s.NewIntVar(35, 50)
		tasks := make([]Task, 0, 40)
		assumps := make([]engine.Predicate, 0, 81)
		for range 39 {
			v := s.NewIntVar(-5, 20)
			tasks = append(tasks, Task{Start: v, Duration: 2, Demand: engine.ConstVar(2)})
			assumps = append(assumps, v.GE(0), v.LE(2))
		}
		x := s.NewIntVar(-5, 20)
		tasks = append(tasks, Task{Start: x, Duration: 1, Demand: engine.ConstVar(1)})
		assumps = append(assumps, x.GE(0), x.LE(3), capVar.LE(35))

		prop := NewTimeTableEdgeFinding(tasks, capVar)
		var sawConflict, omittedX bool
		prop.debug = &ttefDebug{
			checkConflict: func(_ *TimeTableEdgeFinding, _ *engine.PropagationContext, reason []engine.Predicate) {
				sawConflict = true
				hasX := false
				for _, r := range reason {
					if r.Domain() == x.ID {
						hasX = true
					}
				}
				if !hasX {
					omittedX = true
				}
			},
		}
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		st, _ := s.SolveWithAssumptions(assumps)
		if st != engine.Unsatisfiable {
			t.Fatalf("status=%v, want Unsatisfiable", st)
		}
		if !sawConflict || !omittedX {
			t.Fatalf("sawConflict=%v omittedX=%v, want both true", sawConflict, omittedX)
		}
	})

	t.Run("int64 energy overflow guard skips sweep safely", func(t *testing.T) {
		s := engine.NewSolver()
		starts := make([]engine.IntVar, 3)
		tasks := make([]Task, 3)
		for i := range 3 {
			starts[i] = s.NewIntVar(0, 100)
			tasks[i] = Task{Start: starts[i], Duration: 2_000_000_000, Demand: engine.ConstVar(2_000_000_000)}
		}
		prop := NewTimeTableEdgeFinding(tasks, engine.ConstVar(2_000_000_000))
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		observed := false
		observer := &ttefTestDriverProp{inner: prop}
		observer.fn = func(ctx *engine.PropagationContext) bool {
			observed = true
			for i, st := range starts {
				if ctx.LowerBound(st) != 0 || ctx.UpperBound(st) != 100 {
					t.Fatalf("task %d bounds changed to [%d, %d] despite overflow guard", i, ctx.LowerBound(st), ctx.UpperBound(st))
				}
			}
			return true
		}
		if err := s.AddPropagator(observer); err != nil {
			t.Fatal(err)
		}
		if !observed {
			t.Fatal("expected observer to run without root conflict")
		}
	})
}

func FuzzTimeTableEdgeFinding(f *testing.F) {
	f.Add([]byte{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16})
	f.Add([]byte{0, 1, 2, 3, 2, 1, 0, 3, 1, 2, 3, 0, 2, 2, 1, 1})
	f.Add([]byte{3, 0, 2, 1, 3, 1, 2, 0, 3, 2, 1, 0, 3, 3, 2, 2})
	f.Add([]byte{255, 128, 64, 32, 16, 8, 4, 2, 1, 0, 5, 10, 15, 20, 25, 30})
	f.Add([]byte{7, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73})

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

		variableDem := nextByte()%2 == 1
		n := 3 + nextByte()%2
		s := engine.NewSolver()
		oracle := &ttefTestOracle{t: t, capIdx: -1}

		var capVar engine.IntVar
		if variableDem {
			capLB := int32(1 + nextByte()%3)
			capUB := capLB + int32(nextByte()%3)
			capVar = s.NewIntVar(capLB, capUB)
			oracle.capIdx = len(oracle.doms)
			oracle.doms = append(oracle.doms, ttefTestDomainSpec{id: capVar.ID, lb: capLB, ub: capUB})
		} else {
			c := int32(1 + nextByte()%4)
			capVar = engine.ConstVar(c)
			oracle.capConst = c
		}

		tasks := make([]Task, n)
		starts := make([]engine.IntVar, n)
		durs := make([]int32, n)
		dems := make([]engine.IntVar, n)
		for i := range n {
			lb := int32(-2 + nextByte()%5)
			ub := lb + int32(1+nextByte()%3)
			dur := int32(1 + nextByte()%4)
			st := s.NewIntVar(lb, ub)
			starts[i] = st
			durs[i] = dur
			sIdx := len(oracle.doms)
			oracle.doms = append(oracle.doms, ttefTestDomainSpec{id: st.ID, lb: lb, ub: ub})

			spec := ttefTestTaskSpec{startIdx: sIdx, scale: 1, offset: 0, dur: dur, demIdx: -1}
			if variableDem && nextByte()%2 == 0 {
				dLB := int32(nextByte() % 2)
				dUB := dLB + int32(1+nextByte()%2)
				dv := s.NewIntVar(dLB, dUB)
				dems[i] = dv
				spec.demIdx = len(oracle.doms)
				oracle.doms = append(oracle.doms, ttefTestDomainSpec{id: dv.ID, lb: dLB, ub: dUB})
			} else {
				dc := int32(1 + nextByte()%3)
				dems[i] = engine.ConstVar(dc)
				spec.demConst = dc
			}
			oracle.tasks = append(oracle.tasks, spec)
			tasks[i] = Task{Start: st, Duration: dur, Demand: dems[i]}
		}

		prop := NewTimeTableEdgeFinding(tasks, capVar)
		oracle.attach(prop)
		if err := s.AddPropagator(NewTimeTableGHS(tasks, capVar)); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}

		bfSat := false
		vals := make([]int32, len(oracle.doms))
		var findSat func(idx int)
		findSat = func(idx int) {
			if bfSat {
				return
			}
			if idx == len(oracle.doms) {
				if oracle.isFeasible(vals) {
					bfSat = true
				}
				return
			}
			d := oracle.doms[idx]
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
			ttefTestCheckSchedule(t, gotStarts, durs, gotDems, s.Value(capVar))
		}
	})
}

type ttefTestDriverProp struct {
	inner *TimeTableEdgeFinding
	fn    func(ctx *engine.PropagationContext) bool
}

func (d *ttefTestDriverProp) Init(ctx *engine.InitContext) error {
	return d.inner.Init(ctx)
}

func (d *ttefTestDriverProp) Propagate(ctx *engine.PropagationContext) bool {
	if d.fn != nil {
		return d.fn(ctx)
	}
	return d.inner.Propagate(ctx)
}

func (d *ttefTestDriverProp) Priority() int {
	return d.inner.Priority()
}

func TestTimeTableEdgeFindingSteadyStateZeroAlloc(t *testing.T) {
	rng := rand.New(rand.NewSource(7))
	s := engine.NewSolver()
	const n = 20
	tasks := make([]Task, n)
	for i := range n {
		dur := int32(3 + rng.Intn(4))
		dem := int32(1 + rng.Intn(2))
		lb := int32(i * 2)
		ub := lb + dur + 6
		tasks[i] = Task{Start: s.NewIntVar(lb, ub), Duration: dur, Demand: engine.ConstVar(dem)}
	}
	prop := NewTimeTableEdgeFinding(tasks, engine.ConstVar(6))
	var gotAllocs float64
	driver := &ttefTestDriverProp{inner: prop}
	driver.fn = func(ctx *engine.PropagationContext) bool {
		if !prop.Propagate(ctx) {
			return false
		}
		gotAllocs = testing.AllocsPerRun(50, func() {
			if !prop.Propagate(ctx) {
				t.Fatal("unexpected conflict during zero-alloc check")
			}
		})
		return true
	}
	if err := s.AddPropagator(driver); err != nil {
		t.Fatal(err)
	}
	if gotAllocs != 0 {
		t.Fatalf("steady-state Propagate allocated %.1f times/run, want 0", gotAllocs)
	}
}

func ttefTestBuildBenchProp(b *testing.B, n int, withMP bool) (*engine.Solver, *TimeTableEdgeFinding) {
	b.Helper()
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
	return s, NewTimeTableEdgeFinding(tasks, engine.ConstVar(10))
}

func BenchmarkTimeTableEdgeFinding(b *testing.B) {
	cases := []struct {
		name   string
		n      int
		withMP bool
	}{
		{"WithMP/n=30", 30, true},
		{"WithMP/n=120", 120, true},
		{"WithMP/n=300", 300, true},
		{"NoMP/n=30", 30, false},
		{"NoMP/n=120", 120, false},
	}
	for _, tc := range cases {
		b.Run(tc.name, func(b *testing.B) {
			s, prop := ttefTestBuildBenchProp(b, tc.n, tc.withMP)
			ran := false
			driver := &ttefTestDriverProp{inner: prop}
			driver.fn = func(ctx *engine.PropagationContext) bool {
				if !prop.Propagate(ctx) {
					return false
				}
				ran = true
				b.ResetTimer()
				for b.Loop() {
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
