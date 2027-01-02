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

func TestTimeTableDisjunctiveDirectFiltering(t *testing.T) {
	t.Run("negative duration returns Init error", func(t *testing.T) {
		s := engine.NewSolver()
		x := s.NewIntVar(0, 5)
		err := s.AddPropagator(NewTimeTableDisjunctive([]Task{
			{Start: x, Duration: -1, Demand: engine.ConstVar(1)},
		}, engine.ConstVar(2)))
		if err == nil {
			t.Fatal("expected error for negative duration, got nil")
		}
	})

	t.Run("zero duration, zero demand, and empty task list", func(t *testing.T) {
		s := engine.NewSolver()
		s0 := s.NewIntVar(0, 2)
		s1 := s.NewIntVar(0, 2)
		s2 := s.NewIntVar(0, 2)
		tasks := []Task{
			{Start: s0, Duration: 0, Demand: engine.ConstVar(50)},
			{Start: s1, Duration: 4, Demand: engine.ConstVar(0)},
			{Start: s2, Duration: 2, Demand: engine.ConstVar(3)},
		}
		prop := NewTimeTableDisjunctive(tasks, engine.ConstVar(3))
		ttdrTestAttachVerifier(t, prop)
		if err := s.AddPropagator(prop); err != nil {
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

		// Empty task list still rejects negative capacity.
		sNeg := engine.NewSolver()
		capVar := sNeg.NewIntVar(-2, -1)
		if err := sNeg.AddPropagator(NewTimeTableDisjunctive(nil, capVar)); err != nil {
			t.Fatal(err)
		}
		if st := sNeg.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("negative capacity status=%v, want Unsatisfiable", st)
		}
	})

	t.Run("priority drains after TimeTableGHS", func(t *testing.T) {
		tt := NewTimeTableGHS(nil, engine.ConstVar(1))
		ttdr := NewTimeTableDisjunctive(nil, engine.ConstVar(1))
		if ttdr.Priority() != engine.PriorityGlobal+1 {
			t.Fatalf("priority=%d, want %d", ttdr.Priority(), engine.PriorityGlobal+1)
		}
		if ttdr.Priority() <= tt.Priority() {
			t.Fatalf("TTDR priority %d should be lower-priority (larger) than TT %d", ttdr.Priority(), tt.Priority())
		}
	})

	t.Run("zero-MP pure disjunctive pair LB and mirrored UB pushes at root", func(t *testing.T) {
		// cap = 4, no mandatory parts.
		// Task i: start in [1, 4], dur=3, dem=3 => earliestEnd=4, lst=4, moi=[3, 4], freeEct=4.
		// Task j: start in [0, 6], dur=5, dem=2 => est=0<=3, freeEct=5>4, dem_i+dem_j=5>4 => j pushed to >= 4.
		sLB := engine.NewSolver()
		iLB := sLB.NewIntVar(1, 4) // dur=3 => no MP (earliestEnd=4, lst=4), moi=[3,4]
		jLB := sLB.NewIntVar(0, 6) // dur=5 => est=0<=3, freeEct=5>4 => pushed to >= 4 at root
		pLB := NewTimeTableDisjunctive([]Task{
			{Start: iLB, Duration: 3, Demand: engine.ConstVar(3)},
			{Start: jLB, Duration: 5, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(4))
		ttdrTestAttachVerifier(t, pLB)
		if err := sLB.AddPropagator(pLB); err != nil {
			t.Fatal(err)
		}
		if st, _ := sLB.SolveWithAssumptions([]engine.Predicate{jLB.LE(3)}); st != engine.Unsatisfiable {
			t.Fatalf("LB push j<=3 status=%v, want Unsatisfiable", st)
		}
		if sLB.Statistics().Decisions != 0 {
			t.Fatalf("LB push decisions=%d, want 0", sLB.Statistics().Decisions)
		}

		// Mirrored UB push: i has s in [1, 4], dur=3, dem=3.
		// j has s in [-3, 3], dur=6, dem=2. For s_j >= -1, j covers [-1, 5) ⊇ [3, 4], colliding with i (which always hits 3 or 4).
		// So TTDR must push s_j <= -2 at root!
		sUB := engine.NewSolver()
		iUB := sUB.NewIntVar(1, 4)
		jUB := sUB.NewIntVar(-3, 3)
		pUB := NewTimeTableDisjunctive([]Task{
			{Start: iUB, Duration: 3, Demand: engine.ConstVar(3)},
			{Start: jUB, Duration: 6, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(4))
		ttdrTestAttachVerifier(t, pUB)
		if err := sUB.AddPropagator(pUB); err != nil {
			t.Fatal(err)
		}
		if st, _ := sUB.SolveWithAssumptions([]engine.Predicate{jUB.GE(-1)}); st != engine.Unsatisfiable {
			t.Fatalf("UB push j>=-1 status=%v, want Unsatisfiable", st)
		}
		if sUB.Statistics().Decisions != 0 {
			t.Fatalf("UB push decisions=%d, want 0", sUB.Statistics().Decisions)
		}
	})

	t.Run("Proposition 6 extremity-only ignores interior profile dip", func(t *testing.T) {
		// cap = 5.
		// Two fixed profile tasks give height 2 at t=2 and height 2 at t=5, and height 0 on [3, 5).
		// Task i (no MP): start in [0, 5], dur=3, dem=2 => earliestEnd=3, lst=5, moi=[2, 5], b-a=3 <= dur=3 => extOnly!
		// minCons = min(h(2), h(5)) = min(2, 2) = 2 (ignores h(3)=h(4)=0!).
		// Task j (no MP): start in [2, 6], dur=4, dem=2 => est=2<=2, earliestEnd=6>5.
		// dem_i + dem_j + minCons = 2 + 2 + 2 = 6 > 5 => j MUST be pushed to start_j >= 3 at root!
		s := engine.NewSolver()
		pA := s.NewIntVar(2, 2)
		pB := s.NewIntVar(5, 5)
		ti := s.NewIntVar(0, 5)
		tj := s.NewIntVar(2, 6)
		prop := NewTimeTableDisjunctive([]Task{
			{Start: pA, Duration: 1, Demand: engine.ConstVar(2)},
			{Start: pB, Duration: 1, Demand: engine.ConstVar(2)},
			{Start: ti, Duration: 3, Demand: engine.ConstVar(2)},
			{Start: tj, Duration: 4, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(5))
		ttdrTestAttachVerifier(t, prop)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{tj.LE(2)}); st != engine.Unsatisfiable {
			t.Fatalf("Prop 6 push tj<=2 status=%v, want Unsatisfiable", st)
		}
		if s.Statistics().Decisions != 0 {
			t.Fatalf("Prop 6 push decisions=%d, want 0", s.Statistics().Decisions)
		}
	})

	t.Run("Proposition 7 full-interval min height filters and respects interior dip", func(t *testing.T) {
		// Full-interval case: b - a > freeDur.
		// cap = 5.
		// Task i (no MP): start in [0, 6], dur=3, dem=2 => earliestEnd=3, lst=6, moi=[2, 6], b-a=4 > 3 => NOT extOnly.
		// Task j (no MP): start in [2, 7], dur=5, dem=2 => est=2<=2, earliestEnd=7>6.
		// Case A: profile height = 2 throughout [2, 7) => minCons = 2 => 2+2+2=6>5 => push tj >= 3 at root!
		sA := engine.NewSolver()
		pFull := sA.NewIntVar(2, 2)
		tiA := sA.NewIntVar(0, 6)
		tjA := sA.NewIntVar(2, 7)
		propA := NewTimeTableDisjunctive([]Task{
			{Start: pFull, Duration: 5, Demand: engine.ConstVar(2)},
			{Start: tiA, Duration: 3, Demand: engine.ConstVar(2)},
			{Start: tjA, Duration: 5, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(5))
		ttdrTestAttachVerifier(t, propA)
		if err := sA.AddPropagator(propA); err != nil {
			t.Fatal(err)
		}
		if st, _ := sA.SolveWithAssumptions([]engine.Predicate{tjA.LE(2)}); st != engine.Unsatisfiable {
			t.Fatalf("Prop 7 full push tj<=2 status=%v, want Unsatisfiable", st)
		}
		if sA.Statistics().Decisions != 0 {
			t.Fatalf("Prop 7 full push decisions=%d, want 0", sA.Statistics().Decisions)
		}

		// Case B: profile height = 2 at extremities t=2 and t=6, but height = 0 at t=3..5.
		// Task i CAN sit at [3, 6), missing both extremities! So tj=2 MUST remain feasible!
		sB := engine.NewSolver()
		pB1 := sB.NewIntVar(2, 2)
		pB2 := sB.NewIntVar(6, 6)
		tiB := sB.NewIntVar(0, 6)
		tjB := sB.NewIntVar(2, 7)
		propB := NewTimeTableDisjunctive([]Task{
			{Start: pB1, Duration: 1, Demand: engine.ConstVar(2)},
			{Start: pB2, Duration: 1, Demand: engine.ConstVar(2)},
			{Start: tiB, Duration: 3, Demand: engine.ConstVar(2)},
			{Start: tjB, Duration: 5, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(5))
		ttdrTestAttachVerifier(t, propB)
		if err := sB.AddPropagator(propB); err != nil {
			t.Fatal(err)
		}
		if st, _ := sB.SolveWithAssumptions([]engine.Predicate{tjB.EQ(2)}); st != engine.Satisfiable {
			t.Fatalf("Prop 7 dip tj==2 status=%v, want Satisfiable", st)
		}
	})

	t.Run("pushing task with mandatory part pushes LB and mirrored UB", func(t *testing.T) {
		// cap = 5.
		// Task i has mandatory part: start in [1, 3], dur=4 => MP=[3, 5), freeDur=2, freeEct=3, moi=[2, 5], extOnly=true.
		// Profile tasks at t=2 (dem=2) and t=5 (dem=2) give minCons=2 (ignoring t=3,4).
		// Task j: start in [1, 6], dur=5, dem=2 => est=1<=2, freeEct=6>5 => pushed to >= 3.
		// Mirrored UB: task k has start in [-5, 2], dur=7, dem=2 => no MP (earliestEnd=2=lst),
		// s' in [-9, -2], freeEct'=-2 > -3 => pushed to <= -2.
		s := engine.NewSolver()
		pA := s.NewIntVar(2, 2)
		pB := s.NewIntVar(5, 5)
		ti := s.NewIntVar(1, 3) // dur=4, dem=2, MP=[3,5)
		tj := s.NewIntVar(1, 6) // dur=5, dem=2 -> pushed to >= 3
		tk := s.NewIntVar(-5, 2)
		prop := NewTimeTableDisjunctive([]Task{
			{Start: pA, Duration: 1, Demand: engine.ConstVar(2)},
			{Start: pB, Duration: 1, Demand: engine.ConstVar(2)},
			{Start: ti, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: tj, Duration: 5, Demand: engine.ConstVar(2)},
			{Start: tk, Duration: 7, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(5))
		ttdrTestAttachVerifier(t, prop)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{tj.LE(2)}); st != engine.Unsatisfiable {
			t.Fatalf("MP pushing LB tj<=2 status=%v, want Unsatisfiable", st)
		}
		if s.Statistics().Decisions != 0 {
			t.Fatalf("MP pushing LB decisions=%d, want 0", s.Statistics().Decisions)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{tk.GE(-1)}); st != engine.Unsatisfiable {
			t.Fatalf("MP pushing UB tk>=-1 status=%v, want Unsatisfiable", st)
		}
		if s.Statistics().Decisions != 0 {
			t.Fatalf("MP pushing UB decisions=%d, want 0", s.Statistics().Decisions)
		}
	})

	t.Run("root-entailed-first, highest-demand-first, and slack-lifted reason", func(t *testing.T) {
		// cap in [1, 10], assumed cap <= 5.
		// At t=3 and t=4, three covering MP tasks exist (total height 5 <= cap 5):
		//   tSmall (non-root): start in [2, 4] assumed 3, dur=2, dem=1
		//   tBig   (non-root): start in [2, 4] assumed 3, dur=2, dem=1
		//   tRoot  (root):     start fixed 3, dur=2, dem=3
		// Pushing task i: start in [0, 4], dur=4, dem=2 => moi=[3, 4], extOnly=true.
		// Pushed task j:  start in [2, 5], dur=3, dem=2 => pushed to >= 4.
		// threshold = 5-2-2 = 1: cover selection picks root-entailed tRoot (dem=3)
		// first and stops (omitting both non-root tasks), yielding slack 1 so
		// capacity lifts to <= 6.
		s := engine.NewSolver()
		tSmall := s.NewIntVar(2, 4)
		tBig := s.NewIntVar(2, 4)
		tRoot := s.NewIntVar(3, 3)
		ti := s.NewIntVar(0, 4)
		tj := s.NewIntVar(2, 5)
		capVar := s.NewIntVar(1, 10)

		var capturedPred engine.Predicate
		var capturedReason []engine.Predicate
		prop := NewTimeTableDisjunctive([]Task{
			{Start: tSmall, Duration: 2, Demand: engine.ConstVar(1)},
			{Start: tBig, Duration: 2, Demand: engine.ConstVar(1)},
			{Start: tRoot, Duration: 2, Demand: engine.ConstVar(3)},
			{Start: ti, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: tj, Duration: 3, Demand: engine.ConstVar(2)},
		}, capVar)
		ttdrTestAttachVerifier(t, prop)
		origCheck := prop.debug.checkPost
		prop.debug.checkPost = func(p *TimeTableDisjunctive, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
			origCheck(p, ctx, pred, reason)
			if !pred.IsTrueConst() && pred.Domain() == tj.ID && pred.Kind() == engine.PredGE && pred.Value() == 4 {
				capturedPred = pred
				capturedReason = append([]engine.Predicate(nil), reason...)
			}
		}
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		st, _ := s.SolveWithAssumptions([]engine.Predicate{tSmall.EQ(3), tBig.EQ(3), capVar.LE(5)})
		if st != engine.Unsatisfiable {
			t.Fatalf("expected Unsatisfiable (tSmall+tBig+tRoot+ti=7 > 5), got %v", st)
		}
		if capturedPred == engine.NoPredicate {
			t.Fatal("expected TTDR push [tj >= 4] to be captured")
		}
		sawCapLifted := false
		for _, r := range capturedReason {
			if r.Domain() == tSmall.ID || r.Domain() == tBig.ID || r.Domain() == tRoot.ID {
				t.Fatalf("unexpected covering-task predicate %s in reason %v (expected root-entailed tRoot only and omitted)", r, capturedReason)
			}
			if r.Domain() == capVar.ID {
				if r.Kind() == engine.PredLE && r.Value() == 6 {
					sawCapLifted = true
				} else {
					t.Fatalf("expected capacity lifted to <=6, got %s in %v", r, capturedReason)
				}
			}
		}
		if !sawCapLifted {
			t.Fatalf("expected lifted cap<=6 predicate in reason %v", capturedReason)
		}
	})

	t.Run("standalone mandatory-part overload conflict and peak tightening", func(t *testing.T) {
		s := engine.NewSolver()
		t0 := s.NewIntVar(1, 2) // dur=4 => MP=[2, 5)
		t1 := s.NewIntVar(2, 2) // dur=2 => MP=[2, 4)
		capVar := s.NewIntVar(0, 10)
		prop := NewTimeTableDisjunctive([]Task{
			{Start: t0, Duration: 4, Demand: engine.ConstVar(2)},
			{Start: t1, Duration: 2, Demand: engine.ConstVar(3)},
		}, capVar)
		ttdrTestAttachVerifier(t, prop)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if st := s.Minimize(capVar, nil); st != engine.Satisfiable || s.Value(capVar) != 5 {
			t.Fatalf("min(cap)=(%v, %d), want (Satisfiable, 5)", st, s.Value(capVar))
		}
	})
}

func TestTimeTableDisjunctiveLargeCoverSortFallback(t *testing.T) {
	// Build 42 simultaneous mandatory-part tasks covering [10, 12) so
	// ttdrSortCover crosses its len > 32 slices.SortFunc fallback path:
	//   - 20 root-entailed tasks (dem=2, sum=40), placed after non-root ones
	//     to verify sorting prioritizes root entailment over index and demand;
	//   - 22 non-root tasks (start in [8, 12], dur=4, assumed == 10):
	//     10x dem=1, 10x dem=2, and 2x dem=5 (sum=40, total profile height=80).
	// Pushing task i (dem=20, moi=[10, 11]) and pushed task j (dem=18) under
	// assumed cap <= 80 give threshold=42: the cover keeps all 20 root tasks
	// (sum=40) plus only the lower-indexed dem=5 non-root task (acc=45, slack=2).
	s := engine.NewSolver()
	const nNonRoot = 22
	const nRoot = 20

	tasks := make([]Task, 0, nNonRoot+nRoot+2)
	assumptions := make([]engine.Predicate, 0, nNonRoot+1)
	nonRootStarts := make([]engine.IntVar, 0, nNonRoot)
	var dem5First, dem5Second engine.IntVar

	for k := range nNonRoot {
		st := s.NewIntVar(8, 12)
		var dem int32
		switch {
		case k < 10:
			dem = 1
		case k < 20:
			dem = 2
		case k == 20:
			dem = 5
			dem5First = st
		default:
			dem = 5
			dem5Second = st
		}
		nonRootStarts = append(nonRootStarts, st)
		assumptions = append(assumptions, st.EQ(10))
		tasks = append(tasks, Task{Start: st, Duration: 4, Demand: engine.ConstVar(dem)})
	}
	rootStarts := make([]engine.IntVar, 0, nRoot)
	for range nRoot {
		st := s.NewIntVar(10, 10)
		rootStarts = append(rootStarts, st)
		tasks = append(tasks, Task{Start: st, Duration: 2, Demand: engine.ConstVar(2)})
	}

	ti := s.NewIntVar(8, 11)      // dur=3 => no MP, moi=[10, 11], extOnly=true
	tj := s.NewIntVar(9, 13)      // dur=4 => est=9<=10, freeEct=13>11, pushed >= 11
	capVar := s.NewIntVar(1, 120) // > 80+20+18 so fixing all 42 tasks does not push before cap<=80
	tasks = append(tasks,
		Task{Start: ti, Duration: 3, Demand: engine.ConstVar(20)},
		Task{Start: tj, Duration: 4, Demand: engine.ConstVar(18)},
	)

	var (
		sawLargeCover  bool
		capturedPred   engine.Predicate
		capturedReason []engine.Predicate
	)
	prop := NewTimeTableDisjunctive(tasks, capVar)
	ttdrTestAttachVerifier(t, prop)
	origCheck := prop.debug.checkPost
	prop.debug.checkPost = func(p *TimeTableDisjunctive, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
		for sIdx, stamp := range p.prof.coverCacheStamp {
			if stamp == p.prof.coverCacheGen && p.prof.coverCacheLen[sIdx] > 32 {
				sawLargeCover = true
				break
			}
		}
		origCheck(p, ctx, pred, reason)
		if !pred.IsTrueConst() && pred.Domain() == tj.ID && pred.Kind() == engine.PredGE && pred.Value() == 11 {
			capturedPred = pred
			capturedReason = append([]engine.Predicate(nil), reason...)
		}
	}
	if err := s.AddPropagator(prop); err != nil {
		t.Fatal(err)
	}

	pushAssump := append(append([]engine.Predicate(nil), assumptions...), capVar.LE(80), tj.LE(10))
	if st, _ := s.SolveWithAssumptions(pushAssump); st != engine.Unsatisfiable {
		t.Fatalf("large-cover push status=%v, want Unsatisfiable", st)
	}
	if !sawLargeCover {
		t.Fatal("expected coverAll length > 32 to exercise slices.SortFunc fallback")
	}
	if capturedPred == engine.NoPredicate {
		t.Fatal("expected push [tj >= 11] to be captured")
	}

	rootIDs := make(map[engine.DomainID]bool, len(rootStarts))
	for _, v := range rootStarts {
		rootIDs[v.ID] = true
	}
	nonRootIDs := make(map[engine.DomainID]bool, len(nonRootStarts))
	for _, v := range nonRootStarts {
		nonRootIDs[v.ID] = true
	}

	sawDem5First := false
	sawCapLifted := false
	for _, r := range capturedReason {
		dom := r.Domain()
		if rootIDs[dom] {
			t.Fatalf("root-entailed task predicate %s should be omitted from reason %v", r, capturedReason)
		}
		if dom == dem5First.ID {
			sawDem5First = true
		} else if dom == dem5Second.ID || nonRootIDs[dom] {
			t.Fatalf("unexpected non-root covering predicate %s in reason %v (expected lower-indexed dem=5 task only)", r, capturedReason)
		}
		if dom == capVar.ID {
			if r.Kind() == engine.PredLE && r.Value() == 82 {
				sawCapLifted = true
			} else {
				t.Fatalf("expected capacity lifted to <=82, got %s in %v", r, capturedReason)
			}
		}
	}
	if !sawDem5First {
		t.Fatalf("expected lower-indexed dem=5 non-root task in reason %v", capturedReason)
	}
	if !sawCapLifted {
		t.Fatalf("expected lifted cap<=82 in reason %v", capturedReason)
	}

	// Also exercise the >32 cover sort during mandatory-part overload conflicts
	// on a fresh solver so learned nogoods from the push check cannot shortcut it.
	sOv := engine.NewSolver()
	ovTasks := make([]Task, 0, nNonRoot+nRoot)
	ovAssump := make([]engine.Predicate, 0, nNonRoot+1)
	for k := range nNonRoot {
		st := sOv.NewIntVar(8, 12)
		var dem int32
		switch {
		case k < 10:
			dem = 1
		case k < 20:
			dem = 2
		default:
			dem = 5
		}
		ovAssump = append(ovAssump, st.EQ(10))
		ovTasks = append(ovTasks, Task{Start: st, Duration: 4, Demand: engine.ConstVar(dem)})
	}
	for range nRoot {
		st := sOv.NewIntVar(10, 10)
		ovTasks = append(ovTasks, Task{Start: st, Duration: 2, Demand: engine.ConstVar(2)})
	}
	ovCap := sOv.NewIntVar(1, 120)
	ovAssump = append([]engine.Predicate{ovCap.LE(79)}, ovAssump...)
	ovProp := NewTimeTableDisjunctive(ovTasks, ovCap)
	ttdrTestAttachVerifier(t, ovProp)
	sawOverloadLargeCover := false
	origConflict := ovProp.debug.checkConflict
	ovProp.debug.checkConflict = func(p *TimeTableDisjunctive, ctx *engine.PropagationContext, reason []engine.Predicate) {
		if len(p.prof.coverBuf) > 32 {
			sawOverloadLargeCover = true
		}
		origConflict(p, ctx, reason)
	}
	if err := sOv.AddPropagator(ovProp); err != nil {
		t.Fatal(err)
	}
	if st, _ := sOv.SolveWithAssumptions(ovAssump); st != engine.Unsatisfiable {
		t.Fatalf("large-cover overload status=%v, want Unsatisfiable", st)
	}
	if !sawOverloadLargeCover {
		t.Fatal("expected overload coverAll length > 32 to exercise slices.SortFunc fallback")
	}
}

func TestTimeTableDisjunctiveMaxHeightAndCutoffEarlyExits(t *testing.T) {
	t.Run("O(1) exit skips candidate selection when top two demands fit beside peak", func(t *testing.T) {
		s := engine.NewSolver()
		prof := s.NewIntVar(3, 3) // dur=2 => maxHeight=2
		t0 := s.NewIntVar(1, 4)   // dur=3, dem=2
		t1 := s.NewIntVar(0, 6)   // dur=5, dem=2
		prop := NewTimeTableDisjunctive([]Task{
			{Start: prof, Duration: 2, Demand: engine.ConstVar(2)},
			{Start: t0, Duration: 3, Demand: engine.ConstVar(2)},
			{Start: t1, Duration: 5, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(6))
		ttdrTestAttachVerifier(t, prop)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if len(prop.pushing) != 0 || len(prop.pushed) != 0 {
			t.Fatalf("expected O(1) early exit with empty candidate buffers, got pushing=%d pushed=%d",
				len(prop.pushing), len(prop.pushed))
		}
	})

	t.Run("otherMaxDem uses maxDem2 for unique max demand task", func(t *testing.T) {
		// cap=10, profile height=2 at t=2 and height=4 at t=5 (maxHeight=4).
		// Unfixed demands: tMax=5, tA=2, tB=2 => maxDem1=5, maxDem2=2.
		// Global gate: 10-5-2=3 < maxHeight(4), so selectPushingCandidates runs.
		// For tMax, otherMax=maxDem2=2 gives cutoff=10-2-5=3 >= h(2)=2, so tMax
		// is excluded without querying moiB (using maxDem1=5 would give cutoff=0).
		s := engine.NewSolver()
		pA := s.NewIntVar(2, 2)
		pB := s.NewIntVar(5, 5)
		tMax := s.NewIntVar(0, 5) // dur=3 => moi=[2, 5], extOnly=true
		tA := s.NewIntVar(10, 14) // dur=3 => moi=[12, 14], height=0
		tB := s.NewIntVar(10, 14) // dur=3 => moi=[12, 14], height=0
		prop := NewTimeTableDisjunctive([]Task{
			{Start: pA, Duration: 1, Demand: engine.ConstVar(2)},
			{Start: pB, Duration: 1, Demand: engine.ConstVar(4)},
			{Start: tMax, Duration: 3, Demand: engine.ConstVar(5)},
			{Start: tA, Duration: 3, Demand: engine.ConstVar(2)},
			{Start: tB, Duration: 3, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(10))
		ttdrTestAttachVerifier(t, prop)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if len(prop.pushing) != 0 {
			t.Fatalf("expected tMax to be filtered via otherMax=maxDem2, got pushing=%v", prop.pushing)
		}
	})

	t.Run("negative cutoff preserves exact minCons for extOnly and full-interval pushes", func(t *testing.T) {
		// cap=6, maxDem1=4 (ti), maxDem2=3 (tOther) => ti has cutoff=6-4-3=-1 < 0.
		// Task tj has dem=1 < maxDem2; exact minCons=2 is required so gap=0 < 1
		// pushes tj >= 3 at root (a placeholder minCons=0 would give gap=2 and miss it).
		for _, tc := range []struct {
			name string
			full bool
		}{
			{"extOnly", false},
			{"fullInterval", true},
		} {
			t.Run(tc.name, func(t *testing.T) {
				s := engine.NewSolver()
				ti := s.NewIntVar(0, 5)      // dur=3 => moi=[2, 5]
				tOther := s.NewIntVar(9, 10) // dur=2, dem=3 sets maxDem2=3
				var tj engine.IntVar
				tasks := []Task{
					{Start: ti, Duration: 3, Demand: engine.ConstVar(4)},
					{Start: tOther, Duration: 2, Demand: engine.ConstVar(3)},
				}
				if tc.full {
					pFull := s.NewIntVar(2, 2)
					ti = s.NewIntVar(0, 6) // dur=3 => moi=[2, 6], b-a=4 > 3 (full interval)
					tj = s.NewIntVar(2, 7) // dur=5 => pushed >= 3
					tasks = []Task{
						{Start: pFull, Duration: 5, Demand: engine.ConstVar(2)},
						{Start: ti, Duration: 3, Demand: engine.ConstVar(4)},
						{Start: tOther, Duration: 2, Demand: engine.ConstVar(3)},
						{Start: tj, Duration: 5, Demand: engine.ConstVar(1)},
					}
				} else {
					pA := s.NewIntVar(2, 2)
					pB := s.NewIntVar(5, 5)
					tj = s.NewIntVar(1, 6) // dur=5 => pushed >= 3
					tasks = append(tasks,
						Task{Start: pA, Duration: 1, Demand: engine.ConstVar(2)},
						Task{Start: pB, Duration: 1, Demand: engine.ConstVar(2)},
						Task{Start: tj, Duration: 5, Demand: engine.ConstVar(1)},
					)
				}
				prop := NewTimeTableDisjunctive(tasks, engine.ConstVar(6))
				ttdrTestAttachVerifier(t, prop)
				if err := s.AddPropagator(prop); err != nil {
					t.Fatal(err)
				}
				if st, _ := s.SolveWithAssumptions([]engine.Predicate{tj.LE(2)}); st != engine.Unsatisfiable {
					t.Fatalf("tj<=2 status=%v, want Unsatisfiable", st)
				}
				if s.Statistics().Decisions != 0 {
					t.Fatalf("decisions=%d, want 0", s.Statistics().Decisions)
				}
			})
		}
	})
}

func TestTimeTableDisjunctiveTaskWorkSize(t *testing.T) {
	if got := unsafe.Sizeof(ttdrTaskWork{}); got != 64 {
		t.Fatalf("unsafe.Sizeof(ttdrTaskWork{}) = %d, want 64", got)
	}
}

func TestTimeTableDisjunctiveMinGapAndFixedTaskSkip(t *testing.T) {
	// cap=7, profile height=2 at t=2 and t=5 (minCons=2).
	// Pushing task i has dem=3 => minGap = 7-3-2 = 2.
	// Fixed tasks keep freeDur=0; light task (dem=2 <= minGap) is excluded
	// from pushed even though it spans moi=[2,5]; heavy task (dem=3) is kept.
	s := engine.NewSolver()
	pA := s.NewIntVar(2, 2)
	pB := s.NewIntVar(5, 5)
	ti := s.NewIntVar(0, 5)     // idx 2: dur=3, dem=3, moi=[2, 5]
	tLight := s.NewIntVar(1, 6) // idx 3: dur=5, dem=2 <= minGap(2)
	tHeavy := s.NewIntVar(1, 6) // idx 4: dur=5, dem=3 > minGap(2)
	prop := NewTimeTableDisjunctive([]Task{
		{Start: pA, Duration: 1, Demand: engine.ConstVar(2)},
		{Start: pB, Duration: 1, Demand: engine.ConstVar(2)},
		{Start: ti, Duration: 3, Demand: engine.ConstVar(3)},
		{Start: tLight, Duration: 5, Demand: engine.ConstVar(2)},
		{Start: tHeavy, Duration: 5, Demand: engine.ConstVar(3)},
	}, engine.ConstVar(7))
	ttdrTestAttachVerifier(t, prop)
	origCheck := prop.debug.checkPost
	sawPush := false
	prop.debug.checkPost = func(p *TimeTableDisjunctive, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
		origCheck(p, ctx, pred, reason)
		if !pred.IsTrueConst() && pred.Domain() == tHeavy.ID && pred.Kind() == engine.PredGE && pred.Value() == 3 {
			sawPush = true
			if slices.Contains(p.unfixed, int32(0)) || slices.Contains(p.unfixed, int32(1)) {
				t.Fatalf("expected fixed profile tasks excluded from unfixed list, got %v", p.unfixed)
			}
			for _, j := range p.pushed {
				if j == 0 || j == 1 || j == 3 {
					t.Fatalf("unexpected task %d in pushed buffer %v (minGap should exclude fixed and dem<=2 tasks)", j, p.pushed)
				}
			}
			if !slices.Contains(p.pushed, int32(4)) {
				t.Fatalf("expected heavy task 4 in pushed buffer %v", p.pushed)
			}
		}
	}
	if err := s.AddPropagator(prop); err != nil {
		t.Fatal(err)
	}
	if !sawPush {
		t.Fatal("expected root push [tHeavy >= 3]")
	}
	if st, _ := s.SolveWithAssumptions([]engine.Predicate{tHeavy.LE(2)}); st != engine.Unsatisfiable {
		t.Fatalf("tHeavy<=2 status=%v, want Unsatisfiable", st)
	}
	if s.Statistics().Decisions != 0 {
		t.Fatalf("decisions=%d, want 0", s.Statistics().Decisions)
	}
}

func TestTimeTableDisjunctiveMirroredProfileReuse(t *testing.T) {
	t.Run("backward pass reuses unmirrored profile without version bump on zero-push forward pass", func(t *testing.T) {
		// Profile covers t=2 (h=2), zero gap on [3, 5), and t=5 (h=2).
		// Pushing task i has moi=[2, 5], freeDur=3, extOnly=true (minCons=2).
		// Pushed task k sits on the upper-bound side only (start in [-2, 2], dur=4):
		// forward est_k=-2<=2, freeEct_k=2<=5 (zero forward pushes);
		// backward lct_k=6>5, backFreeEst_k=2<=2 (pushes k <= 1) using the
		// exact same unmirrored Profile without rebuilding or bumping version.
		s := engine.NewSolver()
		pA := s.NewIntVar(2, 2)
		pB := s.NewIntVar(5, 5)
		ti := s.NewIntVar(0, 5)
		tk := s.NewIntVar(-2, 2)
		prop := NewTimeTableDisjunctive([]Task{
			{Start: pA, Duration: 1, Demand: engine.ConstVar(2)},
			{Start: pB, Duration: 1, Demand: engine.ConstVar(2)},
			{Start: ti, Duration: 3, Demand: engine.ConstVar(2)},
			{Start: tk, Duration: 4, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(5))
		ttdrTestAttachVerifier(t, prop)
		origCheck := prop.debug.checkPost
		sawBackwardPush := false
		var versionAtPush uint64
		prop.debug.checkPost = func(p *TimeTableDisjunctive, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
			origCheck(p, ctx, pred, reason)
			if !pred.IsTrueConst() && pred.Domain() == tk.ID && pred.Kind() == engine.PredLE && pred.Value() == 1 {
				sawBackwardPush = true
				versionAtPush = p.prof.version
				if p.prof.scpDirty {
					t.Fatal("expected Profile cover lookup to keep scp synced before backward push explanation")
				}
			}
		}
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if !sawBackwardPush {
			t.Fatal("expected backward push [tk <= 1] via reused unmirrored profile")
		}
		if versionAtPush != 1 {
			t.Fatalf("prof.version at backward push = %d, want 1 (single build, no rebuild)", versionAtPush)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{tk.GE(2)}); st != engine.Unsatisfiable {
			t.Fatalf("tk>=2 status=%v, want Unsatisfiable", st)
		}
		if s.Statistics().Decisions != 0 {
			t.Fatalf("decisions=%d, want 0", s.Statistics().Decisions)
		}
	})
}

func TestTimeTableDisjunctiveNearMaxInt32Boundaries(t *testing.T) {
	const m = int32(math.MaxInt32)

	t.Run("zero-MP LB and mirrored UB pushes with large demands", func(t *testing.T) {
		// dem_i + dem_j = 2*m - 11 > cap = m - 2 overflows int32 if not kept in int64.
		sLB := engine.NewSolver()
		iLB := sLB.NewIntVar(m-10, m-6) // dur=4 => no MP, moi=[m-7, m-6], freeEct=m-6
		jLB := sLB.NewIntVar(m-12, m-3) // dur=8 => est=m-12<=m-7, freeEct=m-4>m-6 => pushed >= m-6
		pLB := NewTimeTableDisjunctive([]Task{
			{Start: iLB, Duration: 4, Demand: engine.ConstVar(m - 5)},
			{Start: jLB, Duration: 8, Demand: engine.ConstVar(m - 6)},
		}, engine.ConstVar(m-2))
		ttdrTestAttachVerifier(t, pLB)
		if err := sLB.AddPropagator(pLB); err != nil {
			t.Fatal(err)
		}
		if st, _ := sLB.SolveWithAssumptions([]engine.Predicate{jLB.LE(m - 7)}); st != engine.Unsatisfiable {
			t.Fatalf("near-MaxInt32 LB push j<=m-7 status=%v, want Unsatisfiable", st)
		}
		if sLB.Statistics().Decisions != 0 {
			t.Fatalf("near-MaxInt32 LB push decisions=%d, want 0", sLB.Statistics().Decisions)
		}
		if st := sLB.Solve(); st != engine.Satisfiable {
			t.Fatalf("near-MaxInt32 LB sat status=%v, want Satisfiable", st)
		}
		if !ttdrTestCheckSchedule([]int32{sLB.Value(iLB), sLB.Value(jLB)}, []int32{4, 8}, []int32{m - 5, m - 6}, m-2) {
			t.Fatalf("near-MaxInt32 LB invalid schedule: i=%d j=%d", sLB.Value(iLB), sLB.Value(jLB))
		}

		// Mirrored UB push at the MaxInt32-1 horizon boundary.
		sUB := engine.NewSolver()
		iUB := sUB.NewIntVar(m-10, m-6) // dur=4 => moi=[m-7, m-6]
		kUB := sUB.NewIntVar(m-13, m-7) // dur=6 => no MP, free part spans [m-7, m-6] for k>=m-11 => pushed <= m-12
		pUB := NewTimeTableDisjunctive([]Task{
			{Start: iUB, Duration: 4, Demand: engine.ConstVar(m - 5)},
			{Start: kUB, Duration: 6, Demand: engine.ConstVar(m - 6)},
		}, engine.ConstVar(m-2))
		ttdrTestAttachVerifier(t, pUB)
		if err := sUB.AddPropagator(pUB); err != nil {
			t.Fatal(err)
		}
		if st, _ := sUB.SolveWithAssumptions([]engine.Predicate{kUB.GE(m - 11)}); st != engine.Unsatisfiable {
			t.Fatalf("near-MaxInt32 UB push k>=m-11 status=%v, want Unsatisfiable", st)
		}
		if sUB.Statistics().Decisions != 0 {
			t.Fatalf("near-MaxInt32 UB push decisions=%d, want 0", sUB.Statistics().Decisions)
		}
		if st := sUB.Solve(); st != engine.Satisfiable {
			t.Fatalf("near-MaxInt32 UB sat status=%v, want Satisfiable", st)
		}
		if !ttdrTestCheckSchedule([]int32{sUB.Value(iUB), sUB.Value(kUB)}, []int32{4, 6}, []int32{m - 5, m - 6}, m-2) {
			t.Fatalf("near-MaxInt32 UB invalid schedule: i=%d k=%d", sUB.Value(iUB), sUB.Value(kUB))
		}
	})

	t.Run("mandatory part crossing MaxInt32 with variable capacity", func(t *testing.T) {
		s := engine.NewSolver()
		prof := s.NewIntVar(m-10, m-10) // dur=20 => fixed profile height 3 across [m-10, m+10)
		ti := s.NewIntVar(m-8, m-4)     // dur=12 => est+dur = m+4 > MaxInt32, MP=[m-4, m+4), freeEct=m-4
		tj := s.NewIntVar(m-11, m-2)    // dur=18 => covers [m-5, m+4] when j<=m-5 => pushed >= m-4
		capVar := s.NewIntVar(m-10, m-1)
		prop := NewTimeTableDisjunctive([]Task{
			{Start: prof, Duration: 20, Demand: engine.ConstVar(3)},
			{Start: ti, Duration: 12, Demand: engine.ConstVar(m - 6)},
			{Start: tj, Duration: 18, Demand: engine.ConstVar(2)},
		}, capVar)
		ttdrTestAttachVerifier(t, prop)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{capVar.LE(m - 2), tj.LE(m - 5)}); st != engine.Unsatisfiable {
			t.Fatalf("crossing-MaxInt32 push status=%v, want Unsatisfiable", st)
		}
		if s.Statistics().Decisions != 0 {
			t.Fatalf("crossing-MaxInt32 push decisions=%d, want 0", s.Statistics().Decisions)
		}
		if st := s.Solve(); st != engine.Satisfiable {
			t.Fatalf("crossing-MaxInt32 sat status=%v, want Satisfiable", st)
		}
		if !ttdrTestCheckSchedule(
			[]int32{s.Value(prof), s.Value(ti), s.Value(tj)},
			[]int32{20, 12, 18},
			[]int32{3, m - 6, 2},
			s.Value(capVar),
		) {
			t.Fatalf("crossing-MaxInt32 invalid schedule: prof=%d i=%d j=%d cap=%d",
				s.Value(prof), s.Value(ti), s.Value(tj), s.Value(capVar))
		}
	})

	t.Run("push bound at MaxInt32-1 conflicts cleanly", func(t *testing.T) {
		s := engine.NewSolver()
		ti := s.NewIntVar(m-10, m-1) // dur=10 => MP=[m-1, m), freeDur=9, freeEct=m-1, moi=[m-2, m]
		tj := s.NewIntVar(m-12, m-2) // dur=15 => est<=m-2, freeEct=m+3>m => pushed >= m-1 (> ub)
		prop := NewTimeTableDisjunctive([]Task{
			{Start: ti, Duration: 10, Demand: engine.ConstVar(m - 5)},
			{Start: tj, Duration: 15, Demand: engine.ConstVar(m - 6)},
		}, engine.ConstVar(m-2))
		ttdrTestAttachVerifier(t, prop)
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}
		if st := s.Solve(); st != engine.Unsatisfiable {
			t.Fatalf("MaxInt32-1 push conflict status=%v, want Unsatisfiable", st)
		}
		if s.Statistics().Decisions != 0 {
			t.Fatalf("MaxInt32-1 push conflict decisions=%d, want 0", s.Statistics().Decisions)
		}
	})
}

func ttdrTestCheckSchedule(starts, durs, dems []int32, capVal int32) bool {
	if capVal < 0 {
		return false
	}
	for i := range starts {
		if durs[i] == 0 || dems[i] == 0 {
			continue
		}
		tm := int64(starts[i])
		var usage int64
		for j := range starts {
			sj := int64(starts[j])
			if durs[j] > 0 && sj <= tm && tm < sj+int64(durs[j]) {
				usage += int64(dems[j])
			}
		}
		if usage > int64(capVal) {
			return false
		}
	}
	return true
}

func TestTimeTableDisjunctiveBruteForceOracleConstantDemands(t *testing.T) {
	rng := rand.New(rand.NewSource(1404))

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
				if ttdrTestCheckSchedule(starts, durs, dems, capVal) {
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

			prop := NewTimeTableDisjunctive(tasks, engine.ConstVar(capVal))
			ttdrTestAttachVerifier(t, prop)
			if err := s.AddPropagator(prop); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}

			got := 0
			gotStarts := make([]int32, nTasks)
			st := s.SolveAll(startViews, func(sol engine.Solution) bool {
				for i := range nTasks {
					gotStarts[i] = sol.Value(startViews[i])
				}
				if !ttdrTestCheckSchedule(gotStarts, durs, dems, capVal) {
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

func TestTimeTableDisjunctiveVariableDemandsAndCapacityOracle(t *testing.T) {
	rng := rand.New(rand.NewSource(1505))

	for trial := range 20 {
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
			dLB[i] = int32(rng.Intn(2))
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
					if ttdrTestCheckSchedule(starts, durs, dems, c) {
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
					u := s.NewIntVar(-dUB[i], -dLB[i])
					demVars[i] = u.Negate()
				} else {
					demVars[i] = s.NewIntVar(dLB[i], dUB[i])
				}
				tasks[i] = Task{Start: startVars[i], Duration: durs[i], Demand: demVars[i]}
				allVars = append(allVars, startVars[i], demVars[i])
			}
			var capVar engine.IntVar
			if trial%2 == 1 {
				uCap := s.NewIntVar(-capUB, -capLB)
				capVar = uCap.Negate()
			} else {
				capVar = s.NewIntVar(capLB, capUB)
			}
			allVars = append(allVars, capVar)

			prop := NewTimeTableDisjunctive(tasks, capVar)
			ttdrTestAttachVerifier(t, prop)
			if err := s.AddPropagator(prop); err != nil {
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
				if !ttdrTestCheckSchedule(gotStarts, durs, gotDems, sol.Value(capVar)) {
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

func TestTimeTableDisjunctiveSharedStartsAndViewsVerified(t *testing.T) {
	rng := rand.New(rand.NewSource(1707))
	for trial := range 15 {
		nVars := 3
		vLB := make([]int32, nVars)
		vUB := make([]int32, nVars)
		for i := range nVars {
			vLB[i] = int32(rng.Intn(3))
			vUB[i] = vLB[i] + int32(2+rng.Intn(3))
		}
		type taskSpec struct {
			varIdx int
			scale  int32
			offset int32
			dur    int32
			dem    int32
		}
		specs := []taskSpec{
			{0, 1, 0, int32(1 + rng.Intn(3)), int32(1 + rng.Intn(3))},
			{0, -1, vUB[0] + vLB[0], int32(1 + rng.Intn(3)), int32(1 + rng.Intn(3))},
			{0, 2, 0, int32(1 + rng.Intn(2)), int32(1 + rng.Intn(2))},
			{1, 1, int32(rng.Intn(2)), int32(1 + rng.Intn(3)), int32(1 + rng.Intn(3))},
			{2, 1, 0, int32(1 + rng.Intn(3)), int32(1 + rng.Intn(3))},
		}
		capVal := int32(3 + rng.Intn(4))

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
				if ttdrTestCheckSchedule(starts, durs, dems, capVal) {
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
			prop := NewTimeTableDisjunctive(tasks, engine.ConstVar(capVal))
			ttdrTestAttachVerifier(t, prop)
			if err := s.AddPropagator(prop); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}
			got := 0
			st := s.SolveAll(vars, func(sol engine.Solution) bool {
				for i := range specs {
					starts[i] = sol.Value(tasks[i].Start)
				}
				if !ttdrTestCheckSchedule(starts, durs, dems, capVal) {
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

func TestTimeTableDisjunctiveMiniRCPSPOptimum(t *testing.T) {
	durs := []int32{3, 2, 4, 2, 3}
	dems := []int32{2, 3, 2, 2, 2}
	const capVal = int32(4)

	for _, withTT := range []bool{false, true} {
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
			if withTT {
				if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(capVal))); err != nil {
					t.Fatal(err)
				}
			}
			prop := NewTimeTableDisjunctive(tasks, engine.ConstVar(capVal))
			ttdrTestAttachVerifier(t, prop)
			if err := s.AddPropagator(prop); err != nil {
				t.Fatal(err)
			}

			st := s.Minimize(makespan, nil)
			if st != engine.Satisfiable {
				t.Fatalf("withTT=%v useCPIP=%v RCPSP status=%v, want Satisfiable", withTT, useCPIP, st)
			}
			sol := s.Solution()
			gotStarts := make([]int32, len(durs))
			for i := range durs {
				gotStarts[i] = sol.Value(starts[i])
			}
			if !ttdrTestCheckSchedule(gotStarts, durs, dems, capVal) {
				t.Fatalf("withTT=%v useCPIP=%v invalid cumulative schedule: %v", withTT, useCPIP, gotStarts)
			}
			for _, e := range precedences {
				if gotStarts[e[0]]+durs[e[0]] > gotStarts[e[1]] {
					t.Fatalf("withTT=%v useCPIP=%v violated precedence %v: %v", withTT, useCPIP, e, gotStarts)
				}
			}
			if got := sol.Value(makespan); got != 9 {
				t.Fatalf("withTT=%v useCPIP=%v RCPSP makespan = %d, want 9 (starts=%v)", withTT, useCPIP, got, gotStarts)
			}
		}
	}
}

func TestTimeTableDisjunctiveBacktrackRestartAssumptionsStress(t *testing.T) {
	rng := rand.New(rand.NewSource(1909))

	for _, cfg := range []struct {
		name    string
		nTasks  int
		varDem  bool
		useCPIP bool
	}{
		{"const_n16_1uip", 16, false, false},
		{"const_n16_cpip", 16, false, true},
		{"vardem_n14_1uip", 14, true, false},
		{"vardem_n14_cpip", 14, true, true},
	} {
		t.Run(cfg.name, func(t *testing.T) {
			opts := engine.DefaultOptions
			opts.UseCPIP = cfg.useCPIP
			opts.InitialRestartConflicts = 3
			opts.RestartConflictsInc = 3
			opts.ConflictBeforeReduce = 10
			opts.ConflictBeforeReduceInc = 10
			opts.MaxConflicts = 600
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

			prop := NewTimeTableDisjunctive(tasks, capVar)
			ttdrTestAttachVerifier(t, prop)
			if err := s.AddPropagator(prop); err != nil {
				t.Fatal(err)
			}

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
					if !ttdrTestCheckSchedule(gs, durs, gd, sol.Value(capVar)) {
						t.Fatalf("assumptions tight=%d produced invalid schedule", tight)
					}
				}
			}

			st := s.Minimize(makespan, nil)
			if st == engine.Satisfiable || s.Statistics().Solutions > 0 {
				sol := s.Solution()
				gs := make([]int32, n)
				gd := make([]int32, n)
				for i := range n {
					gs[i] = sol.Value(starts[i])
					gd[i] = sol.Value(demVars[i])
				}
				if !ttdrTestCheckSchedule(gs, durs, gd, sol.Value(capVar)) {
					t.Fatalf("Minimize produced invalid schedule")
				}
			}
		})
	}
}

type ttdrTestDriverProp struct {
	inner *TimeTableDisjunctive
	fn    func(ctx *engine.PropagationContext) bool
}

func (d *ttdrTestDriverProp) Init(ctx *engine.InitContext) error {
	return d.inner.Init(ctx)
}

func (d *ttdrTestDriverProp) Propagate(ctx *engine.PropagationContext) bool {
	if d.fn != nil {
		return d.fn(ctx)
	}
	return d.inner.Propagate(ctx)
}

func (d *ttdrTestDriverProp) Priority() int {
	return d.inner.Priority()
}

func TestTimeTableDisjunctiveSteadyStateZeroAlloc(t *testing.T) {
	rng := rand.New(rand.NewSource(2202))
	s := engine.NewSolver()
	const n = 24
	tasks := make([]Task, n)
	for i := range n {
		dur := int32(4 + rng.Intn(4))
		dem := int32(1 + rng.Intn(2))
		base := int32(i * 3)
		var lb, ub int32
		if i%3 == 0 {
			// Mandatory part of length 2.
			lb, ub = base, base+dur-2
		} else {
			// Wide slack window overlapping nearby MPs.
			lb, ub = base, base+dur+6
		}
		tasks[i] = Task{Start: s.NewIntVar(lb, ub), Duration: dur, Demand: engine.ConstVar(dem)}
	}
	prop := NewTimeTableDisjunctive(tasks, engine.ConstVar(6))
	var gotAllocs float64
	driver := &ttdrTestDriverProp{inner: prop}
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

// ---------------------------------------------------------------------------
// Independent explanation-soundness oracle for TimeTableDisjunctive
// ---------------------------------------------------------------------------

func ttdrTestAttachVerifier(t *testing.T, p *TimeTableDisjunctive) {
	t.Helper()
	p.debug = &ttdrDebug{
		checkPost: func(p *TimeTableDisjunctive, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) {
			ttdrTestVerifyReason(t, p, ctx, pred, reason, false)
		},
		checkConflict: func(p *TimeTableDisjunctive, ctx *engine.PropagationContext, reason []engine.Predicate) {
			ttdrTestVerifyReason(t, p, ctx, engine.NoPredicate, reason, true)
		},
	}
}

func ttdrTestApplyPredToBounds(
	domLB, domUB map[engine.DomainID]int64,
	ctx *engine.PropagationContext,
	pred engine.Predicate,
) bool {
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

func ttdrTestRelaxedBounds(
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

type ttdrTestMPEvent struct {
	time  int64
	delta int64
}

type ttdrTestSeg struct {
	start  int64
	end    int64
	height int64
}

func ttdrTestBuildProfileExcluding(
	tasks []Task,
	domLB, domUB map[engine.DomainID]int64,
	ctx *engine.PropagationContext,
	exA, exB int,
) (segs []ttdrTestSeg, maxHeight int64) {
	var evs []ttdrTestMPEvent
	for k, task := range tasks {
		if k == exA || k == exB {
			continue
		}
		demLB, _ := ttdrTestRelaxedBounds(domLB, domUB, ctx, task.Demand)
		if demLB <= 0 {
			continue
		}
		est, lst := ttdrTestRelaxedBounds(domLB, domUB, ctx, task.Start)
		earliestEnd := est + int64(task.Duration)
		if lst < earliestEnd {
			evs = append(evs, ttdrTestMPEvent{time: lst, delta: demLB}, ttdrTestMPEvent{time: earliestEnd, delta: -demLB})
		}
	}
	if len(evs) == 0 {
		return nil, 0
	}
	slices.SortFunc(evs, func(a, b ttdrTestMPEvent) int {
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
		if h > maxHeight {
			maxHeight = h
		}
		if i < len(evs) && h > 0 {
			segs = append(segs, ttdrTestSeg{start: tm, end: evs[i].time, height: h})
		}
	}
	return segs, maxHeight
}

func ttdrTestHeightAtSegs(segs []ttdrTestSeg, tm int64) int64 {
	for _, sg := range segs {
		if sg.start <= tm && tm < sg.end {
			return sg.height
		}
		if sg.start > tm {
			break
		}
	}
	return 0
}

// ttdrTestExistsOverloadedTime checks whether there exists any time point t in
// [lo, hi) where profile(segs, t) > maxAllowed.
func ttdrTestExistsOverloadedTime(segs []ttdrTestSeg, lo, hi, maxAllowed int64) bool {
	if lo >= hi {
		return false
	}
	if maxAllowed < 0 {
		return true
	}
	for _, sg := range segs {
		if sg.end <= lo {
			continue
		}
		if sg.start >= hi {
			break
		}
		if sg.height > maxAllowed {
			return true
		}
	}
	return false
}

// ttdrTestVerifyReason independently verifies that:
//  1. Every predicate in reason is currently true under ctx.
//  2. Intersecting initial domains with reason (and pred.Not() when !isConflict)
//     provably implies a domain wipeout, negative capacity, single-task demand
//     overload, MP overload, peak capacity bound, or a pair (i, j) where NO
//     valid start s_i in [estR_i, lstR_i] can execute alongside ANY start s_j in
//     [estR_j, lstR_j] without overloading the relaxed MP profile of all other tasks.
func ttdrTestVerifyReason(
	t *testing.T,
	p *TimeTableDisjunctive,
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
	if !isConflict && len(reason) == 0 && pred == varGE64(p.prof.capacity, 0) {
		return
	}

	domLB := make(map[engine.DomainID]int64, len(reason)+2)
	domUB := make(map[engine.DomainID]int64, len(reason)+2)
	for _, r := range reason {
		if ttdrTestApplyPredToBounds(domLB, domUB, ctx, r) {
			return
		}
	}
	if !isConflict {
		if ttdrTestApplyPredToBounds(domLB, domUB, ctx, pred.Not()) {
			return
		}
	}

	_, ubCap := ttdrTestRelaxedBounds(domLB, domUB, ctx, p.prof.capacity)
	if ubCap < 0 {
		return
	}

	for _, task := range p.prof.tasks {
		demLB, _ := ttdrTestRelaxedBounds(domLB, domUB, ctx, task.Demand)
		if demLB > ubCap {
			return
		}
	}

	if _, maxH := ttdrTestBuildProfileExcluding(p.prof.tasks, domLB, domUB, ctx, -1, -1); maxH > ubCap {
		return
	}

	// Independent pairwise TTDR check: for a non-conflict push on task j's start,
	// prove that for some pushing task i != j, the mandatory overlap of ALL valid
	// placements of j ([lstR_j, ectR_j)) cannot accommodate ANY valid placement
	// s_i in [estR_i, lstR_i] of task i given the relaxed MP profile of k != i, j.
	if !isConflict {
		for j, tj := range p.prof.tasks {
			if tj.Start.IsConst() || tj.Start.ID != pred.Domain() {
				continue
			}
			demJ, _ := ttdrTestRelaxedBounds(domLB, domUB, ctx, tj.Demand)
			if demJ <= 0 {
				continue
			}
			estJ, lstJ := ttdrTestRelaxedBounds(domLB, domUB, ctx, tj.Start)
			jMPLo := lstJ
			jMPHi := estJ + int64(tj.Duration)
			if jMPLo >= jMPHi {
				continue
			}
			for i, ti := range p.prof.tasks {
				if i == j {
					continue
				}
				demI, _ := ttdrTestRelaxedBounds(domLB, domUB, ctx, ti.Demand)
				if demI <= 0 {
					continue
				}
				segs, _ := ttdrTestBuildProfileExcluding(p.prof.tasks, domLB, domUB, ctx, i, j)
				estI, lstI := ttdrTestRelaxedBounds(domLB, domUB, ctx, ti.Start)
				durI := int64(ti.Duration)
				// Task i must overlap [jMPLo, jMPHi) at some t where segs <= maxAllowed.
				// First verify every placement of i intersects [jMPLo, jMPHi).
				if estI+durI <= jMPLo || lstI >= jMPHi {
					continue
				}
				maxAllowed := ubCap - demI - demJ
				if maxAllowed < 0 {
					return // pure disjunctive overload on every overlapping placement
				}
				if lstI-estI <= 256 {
					allConflict := true
					for sI := estI; sI <= lstI; sI++ {
						lo := max(sI, jMPLo)
						hi := min(sI+durI, jMPHi)
						if !ttdrTestExistsOverloadedTime(segs, lo, hi, maxAllowed) {
							allConflict = false
							break
						}
					}
					if allConflict {
						return
					}
				} else {
					// Analytical check for wide intervals: either full [jMPLo, jMPHi) is
					// overloaded (so any intersection conflicts), or both extremities are
					// overloaded and every placement of i hits one of them.
					fullOverloaded := true
					cur := jMPLo
					for _, sg := range segs {
						if sg.end <= cur {
							continue
						}
						if sg.start >= jMPHi {
							break
						}
						if sg.start > cur || sg.height <= maxAllowed {
							fullOverloaded = false
							break
						}
						cur = sg.end
					}
					if fullOverloaded && cur >= jMPHi {
						return
					}
					if jMPHi-jMPLo-1 <= durI &&
						ttdrTestHeightAtSegs(segs, jMPLo) > maxAllowed &&
						ttdrTestHeightAtSegs(segs, jMPHi-1) > maxAllowed {
						return
					}
				}
			}
		}
	}

	t.Fatalf("unsound TTDR explanation: reason %v does not imply %s (conflict=%v, ubCap=%d, domLB=%v, domUB=%v)",
		reason, pred, isConflict, ubCap, domLB, domUB)
}

func ttdrTestBuildBenchProp(b *testing.B, n int, withMP bool) (*engine.Solver, *TimeTableDisjunctive) {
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
	return s, NewTimeTableDisjunctive(tasks, engine.ConstVar(10))
}

func BenchmarkTimeTableDisjunctive(b *testing.B) {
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
			s, prop := ttdrTestBuildBenchProp(b, tc.n, tc.withMP)
			ran := false
			driver := &ttdrTestDriverProp{inner: prop}
			driver.fn = func(ctx *engine.PropagationContext) bool {
				if !prop.Propagate(ctx) {
					return false
				}
				ran = true
				b.ResetTimer()
				for b.Loop() {
					// Invalidate the clean trail skip so each iteration measures
					// a fresh wakeup rather than Profile.prepare's skip fast path.
					prop.cursor.lastTrailLen = -1
					prop.prof.invalidateClean()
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

func ttdrNaiveCheckPass(est, lst, dur, dem []int64, capUB int64) (overload bool, pushTask int, pushLB int64) {
	n := len(dur)
	// Single-task overload and mandatory-part profile overload.
	minT, maxT := int64(0), int64(0)
	hasMP := false
	for i := range n {
		if dur[i] <= 0 || dem[i] <= 0 {
			continue
		}
		if dem[i] > capUB {
			return true, -1, 0
		}
		if lst[i] < est[i]+dur[i] {
			lo, hi := lst[i], est[i]+dur[i]
			if !hasMP || lo < minT {
				minT = lo
			}
			if !hasMP || hi > maxT {
				maxT = hi
			}
			hasMP = true
		}
	}
	heightAt := func(t int64) int64 {
		var h int64
		for k := range n {
			if dur[k] > 0 && dem[k] > 0 && lst[k] <= t && t < est[k]+dur[k] {
				h += dem[k]
			}
		}
		return h
	}
	if hasMP {
		for t := minT; t < maxT; t++ {
			if heightAt(t) > capUB {
				return true, -1, 0
			}
		}
	}
	for i := range n {
		if dur[i] <= 0 || dem[i] <= 0 {
			continue
		}
		earliestEnd := est[i] + dur[i]
		var freeDur, freeEct, moiA, moiB int64
		hasTaskMP := lst[i] < earliestEnd
		if hasTaskMP {
			freeDur = lst[i] - est[i]
			freeEct = lst[i]
			moiA = lst[i] - 1
			moiB = earliestEnd
		} else {
			freeDur = dur[i]
			freeEct = earliestEnd
			moiA = earliestEnd - 1
			moiB = lst[i]
		}
		if freeDur <= 0 {
			continue
		}
		var minCons int64
		if hasTaskMP || (moiB-moiA) <= freeDur {
			minCons = min(heightAt(moiA), heightAt(moiB))
		} else {
			minCons = heightAt(moiA)
			for t := moiA + 1; t <= moiB; t++ {
				if h := heightAt(t); h < minCons {
					minCons = h
				}
			}
		}
		gap := capUB - dem[i] - minCons
		for j := range n {
			if j == i || dur[j] <= 0 || dem[j] <= gap {
				continue
			}
			jEct := est[j] + dur[j]
			jFreeDur, jFreeEct := dur[j], jEct
			if lst[j] < jEct {
				jFreeDur = lst[j] - est[j]
				jFreeEct = lst[j]
			}
			if jFreeDur <= 0 {
				continue
			}
			if est[j] <= moiA && jFreeEct > moiB {
				return false, j, freeEct
			}
		}
	}
	return false, -1, 0
}

func TestTimeTableDisjunctiveCompletenessAgainstNaiveSpec(t *testing.T) {
	rng := rand.New(rand.NewSource(2028))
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
			slack := dur + int32(rng.Intn(6))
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

		prop := NewTimeTableDisjunctive(tasks, capVar)
		prop.debug = &ttdrDebug{
			checkPost: func(_ *TimeTableDisjunctive, _ *engine.PropagationContext, _ engine.Predicate, _ []engine.Predicate) {
				totalPosts++
			},
			checkConflict: func(_ *TimeTableDisjunctive, _ *engine.PropagationContext, _ []engine.Predicate) {
				totalConflicts++
			},
		}
		if err := s.AddPropagator(prop); err != nil {
			t.Fatal(err)
		}

		observer := &ttdrTestDriverProp{inner: prop}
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
			if ov, pt, plb := ttdrNaiveCheckPass(fEst, fLst, dur, dem, capUB); ov || pt != -1 {
				t.Fatalf("trial %d forward miss: ov=%v pushTask=%d pushLB=%d (curLB=%d)", trial, ov, pt, plb, fEst[max(0, pt)])
			}
			if ov, pt, plb := ttdrNaiveCheckPass(mEst, mLst, dur, dem, capUB); ov || pt != -1 {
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

func FuzzTimeTableDisjunctive(f *testing.F) {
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

		varDem := nextByte()%2 == 1
		n := 3 + nextByte()%2
		s := engine.NewSolver()

		type domSpec struct {
			id     engine.DomainID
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
			doms = append(doms, domSpec{id: capVar.ID, lb: cLB, ub: cUB})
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
			doms = append(doms, domSpec{id: st.ID, lb: lb, ub: ub})
			demIdx[i] = -1
			if varDem && nextByte()%2 == 0 {
				dLB := int32(nextByte() % 2)
				dUB := dLB + int32(1+nextByte()%2)
				dv := s.NewIntVar(dLB, dUB)
				dems[i] = dv
				demIdx[i] = len(doms)
				doms = append(doms, domSpec{id: dv.ID, lb: dLB, ub: dUB})
			} else {
				dc := int32(1 + nextByte()%3)
				dems[i] = engine.ConstVar(dc)
				demConst[i] = dc
			}
			tasks[i] = Task{Start: st, Duration: dur, Demand: dems[i]}
		}

		prop := NewTimeTableDisjunctive(tasks, capVar)
		ttdrTestAttachVerifier(t, prop)
		if err := s.AddPropagator(prop); err != nil {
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
				if ttdrTestCheckSchedule(candStarts, durs, candDems, cv) {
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
			if !ttdrTestCheckSchedule(gotStarts, durs, gotDems, s.Value(capVar)) {
				t.Fatalf("invalid schedule starts=%v durs=%v dems=%v cap=%d", gotStarts, durs, gotDems, s.Value(capVar))
			}
		}
	})
}
