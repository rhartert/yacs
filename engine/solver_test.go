package engine

import (
	"math/rand/v2"
	"slices"
	"testing"
)

// testNotEqualProp is a minimal explained binary propagator (x != y) used to
// test end-to-end CP propagation + CDCL conflict analysis inside engine tests.
type testNotEqualProp struct {
	x, y IntVar
}

func (p *testNotEqualProp) Init(ctx *InitContext) error {
	ctx.WatchAssign(p.x)
	ctx.WatchAssign(p.y)
	return nil
}

func (p *testNotEqualProp) Propagate(ctx *PropagationContext) bool {
	if ctx.IsAssigned(p.x) {
		v := ctx.Value(p.x)
		if !ctx.Post(p.y.NE(v), []Predicate{p.x.EQ(v)}) {
			return false
		}
	}
	if ctx.IsAssigned(p.y) {
		v := ctx.Value(p.y)
		if !ctx.Post(p.x.NE(v), []Predicate{p.y.EQ(v)}) {
			return false
		}
	}
	return true
}

func (p *testNotEqualProp) Priority() int {
	return PriorityFast
}

// testSumLEProp enforces sum(xs) <= rhs with bound-consistent explanations.
type testSumLEProp struct {
	xs     []IntVar
	rhs    int32
	reason []Predicate
}

func (p *testSumLEProp) Init(ctx *InitContext) error {
	for _, x := range p.xs {
		ctx.WatchLowerBound(x)
	}
	return nil
}

func (p *testSumLEProp) Propagate(ctx *PropagationContext) bool {
	var minSum int64
	for _, x := range p.xs {
		minSum += int64(ctx.LowerBound(x))
	}
	if minSum > int64(p.rhs) {
		p.reason = p.reason[:0]
		for _, x := range p.xs {
			p.reason = append(p.reason, x.GE(ctx.LowerBound(x)))
		}
		return ctx.Conflict(p.reason)
	}
	for i, xi := range p.xs {
		lbI := int64(ctx.LowerBound(xi))
		maxAllowed := int64(p.rhs) - (minSum - lbI)
		if maxAllowed < int64(ctx.UpperBound(xi)) {
			p.reason = p.reason[:0]
			for j, xj := range p.xs {
				if j != i {
					p.reason = append(p.reason, xj.GE(ctx.LowerBound(xj)))
				}
			}
			if !ctx.Post(xi.LE(int32(maxAllowed)), p.reason) {
				return false
			}
		}
	}
	return true
}

func (p *testSumLEProp) Priority() int {
	return PriorityFast
}

func TestSolverPigeonholeAndGraphColoring(t *testing.T) {
	// PHP(4, 3): 4 pigeons in 3 holes using testNotEqualProp -> UNSAT.
	for _, useCPIP := range []bool{false, true} {
		opts := DefaultOptions
		opts.UseCPIP = useCPIP
		s := NewSolver(opts)

		pigeons := make([]IntVar, 4)
		for i := range pigeons {
			pigeons[i] = s.NewIntVar(0, 2)
		}
		for i := 0; i < len(pigeons); i++ {
			for j := i + 1; j < len(pigeons); j++ {
				if err := s.AddPropagator(&testNotEqualProp{x: pigeons[i], y: pigeons[j]}); err != nil {
					t.Fatal(err)
				}
			}
		}
		if st := s.Solve(); st != Unsatisfiable {
			t.Fatalf("PHP(4,3) (useCPIP=%v) = %s, want unsatisfiable", useCPIP, st)
		}
	}

	// 3-coloring of 5-cycle C5 -> SAT; validate solution against raw edges.
	s := NewSolver()
	nodes := make([]IntVar, 5)
	for i := range nodes {
		nodes[i] = s.NewIntVar(0, 2)
	}
	edges := [][2]int{{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}}
	for _, e := range edges {
		if err := s.AddPropagator(&testNotEqualProp{x: nodes[e[0]], y: nodes[e[1]]}); err != nil {
			t.Fatal(err)
		}
	}
	if st := s.Solve(); st != Satisfiable {
		t.Fatalf("C5 3-coloring = %s, want satisfiable", st)
	}
	sol := s.Solution()
	for _, e := range edges {
		if sol.Value(nodes[e[0]]) == sol.Value(nodes[e[1]]) {
			t.Fatalf("invalid coloring on edge %v: both %d", e, sol.Value(nodes[e[0]]))
		}
	}
}

func TestSolverSolveAllAndEarlyStop(t *testing.T) {
	// All permutations of 3 variables in [1, 3] (3! = 6 solutions).
	s := NewSolver()
	xs := []IntVar{s.NewIntVar(1, 3), s.NewIntVar(1, 3), s.NewIntVar(1, 3)}
	for i := 0; i < 3; i++ {
		for j := i + 1; j < 3; j++ {
			if err := s.AddPropagator(&testNotEqualProp{x: xs[i], y: xs[j]}); err != nil {
				t.Fatal(err)
			}
		}
	}

	seen := make(map[[3]int32]bool)
	st := s.SolveAll(xs, func(sol Solution) bool {
		tuple := [3]int32{sol.Value(xs[0]), sol.Value(xs[1]), sol.Value(xs[2])}
		if tuple[0] == tuple[1] || tuple[1] == tuple[2] || tuple[0] == tuple[2] {
			t.Errorf("invalid permutation %v", tuple)
		}
		if seen[tuple] {
			t.Errorf("duplicate solution %v", tuple)
		}
		seen[tuple] = true
		return true
	})
	if st != Satisfiable {
		t.Fatalf("SolveAll status = %s, want satisfiable", st)
	}
	if len(seen) != 6 {
		t.Fatalf("SolveAll count = %d, want 6", len(seen))
	}

	// Early stop after 2 solutions.
	s2 := NewSolver()
	ys := []IntVar{s2.NewIntVar(0, 2), s2.NewIntVar(0, 2)}
	count := 0
	st2 := s2.SolveAll(ys, func(Solution) bool {
		count++
		return count < 2
	})
	if st2 != Satisfiable || count != 2 {
		t.Fatalf("early stop SolveAll: status=%s count=%d, want satisfiable/2", st2, count)
	}
}

func TestSolverWithAssumptionsAndCoreVerification(t *testing.T) {
	s := NewSolver()
	xs := make([]IntVar, 5)
	for i := range xs {
		xs[i] = s.NewIntVar(0, 2)
	}
	// Clique on xs[0..3] with only 3 values (0..2) is UNSAT if all 4 pairwise !=,
	// so enforce pairwise != on (0,1), (1,2), (2,0), plus nogood forbidding
	// xs[3] == xs[0] when xs[4] >= 1, etc. Better: simple linear + nogood core test.
	if err := s.AddPropagator(&testSumLEProp{xs: []IntVar{xs[0], xs[1]}, rhs: 2}); err != nil {
		t.Fatal(err)
	}
	if err := s.AddPropagator(&testNotEqualProp{x: xs[0], y: xs[1]}); err != nil {
		t.Fatal(err)
	}
	// Also test deep assumption conflict through clauses/nogoods.
	b := s.NewBoolVar()
	s.AddClause(b.False(), xs[2].GE(2)) // b -> xs[2] >= 2
	s.AddClause(b.False(), xs[3].GE(2)) // b -> xs[3] >= 2
	if err := s.AddPropagator(&testSumLEProp{xs: []IntVar{xs[2], xs[3]}, rhs: 3}); err != nil {
		t.Fatal(err)
	}

	// Case 1: SAT under assumptions.
	assumpsSAT := []Predicate{xs[0].EQ(0), xs[1].GE(1), b.False()}
	st, core := s.SolveWithAssumptions(assumpsSAT)
	if st != Satisfiable || len(core) != 0 {
		t.Fatalf("expected SAT under %v, got (%s, %v)", assumpsSAT, st, core)
	}
	sol := s.Solution()
	if sol.Value(xs[0]) != 0 || sol.Value(xs[1]) < 1 || sol.BoolValue(b) {
		t.Fatalf("solution violated assumptions: x0=%d x1=%d b=%v", sol.Value(xs[0]), sol.Value(xs[1]), sol.BoolValue(b))
	}

	// Case 2: UNSAT under assumptions with irrelevant assumptions mixed in.
	// xs[0] >= 2 and xs[1] >= 1 violates xs[0] + xs[1] <= 2; xs[4] == 1 is irrelevant.
	assumpsUNSAT := []Predicate{xs[4].EQ(1), xs[0].GE(2), xs[1].GE(1)}
	st, core = s.SolveWithAssumptions(assumpsUNSAT)
	if st != Unsatisfiable || len(core) == 0 {
		t.Fatalf("expected UNSAT with non-empty core, got (%s, %v)", st, core)
	}
	assumpMap := map[Predicate]bool{assumpsUNSAT[0]: true, assumpsUNSAT[1]: true, assumpsUNSAT[2]: true}
	for _, p := range core {
		if !assumpMap[p] {
			t.Fatalf("core predicate %s not in assumptions", p)
		}
		if p == xs[4].EQ(1) {
			t.Fatalf("irrelevant assumption %s should not be in core %v", p, core)
		}
	}
	// Independently verify core itself is UNSAT.
	if stCore, _ := s.SolveWithAssumptions(core); stCore != Unsatisfiable {
		t.Fatalf("returned core %v is not UNSAT (got %s)", core, stCore)
	}

	// Case 3: UNSAT triggered by single assumption b == true (via b -> x2>=2 & x3>=2 & x2+x3<=3).
	assumpsB := []Predicate{xs[4].NE(0), b.True()}
	st, core = s.SolveWithAssumptions(assumpsB)
	if st != Unsatisfiable || len(core) != 1 || core[0] != b.True() {
		t.Fatalf("expected core [%s], got (%s, %v)", b.True(), st, core)
	}

	// Case 4: Contradictory pair of assumptions on the same variable.
	assumpsPair := []Predicate{xs[4].GE(2), xs[4].LE(1)}
	st, core = s.SolveWithAssumptions(assumpsPair)
	if st != Unsatisfiable || len(core) != 2 {
		t.Fatalf("expected 2-element contradictory core, got (%s, %v)", st, core)
	}
	if stCore, _ := s.SolveWithAssumptions(core); stCore != Unsatisfiable {
		t.Fatalf("returned contradictory core %v is not UNSAT", core)
	}

	// Solver must remain usable and SAT afterward!
	if st := s.Solve(); st != Satisfiable {
		t.Fatalf("solver should remain SAT after assumption calls, got %s", st)
	}
}

func TestSolverMinimizeMaximizeAndEvents(t *testing.T) {
	// Optimize obj = x + y modeled via obj - x - y <= 0 and -obj + x + y <= 0
	// (using affine Negate views!) subject to x != y, x ∈ [1, 5], y ∈ [1, 5].
	// Min(x+y) = 1 + 2 = 3; Max(x+y) = 5 + 4 = 9.
	buildModel := func(onEv func(SearchEvent)) (*Solver, IntVar, IntVar, IntVar) {
		opts := DefaultOptions
		opts.OnEvent = onEv
		opts.InitialRestartConflicts = 5
		opts.RestartConflictsInc = 5
		s := NewSolver(opts)
		x := s.NewIntVar(1, 5)
		y := s.NewIntVar(1, 5)
		obj := s.NewIntVar(2, 10)
		if err := s.AddPropagator(&testNotEqualProp{x: x, y: y}); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(&testSumLEProp{xs: []IntVar{x, y, obj.Negate()}, rhs: 0}); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(&testSumLEProp{xs: []IntVar{x.Negate(), y.Negate(), obj}, rhs: 0}); err != nil {
			t.Fatal(err)
		}
		return s, x, y, obj
	}

	// Minimize.
	var sawStart, sawSol, sawFinish bool
	sMin, xMin, yMin, objMin := buildModel(func(ev SearchEvent) {
		switch ev.Kind {
		case EventStart:
			sawStart = true
		case EventSolution:
			sawSol = true
			if !ev.HasObjective {
				t.Error("EventSolution during Minimize missing HasObjective")
			}
		case EventFinish:
			sawFinish = true
		}
	})
	var minTrace []int32
	st := sMin.Minimize(objMin, func(sol Solution) {
		minTrace = append(minTrace, sol.Value(objMin))
	})
	if st != Satisfiable {
		t.Fatalf("Minimize status = %s, want satisfiable", st)
	}
	if sMin.Value(objMin) != 3 || sMin.Value(xMin)+sMin.Value(yMin) != 3 || sMin.Value(xMin) == sMin.Value(yMin) {
		t.Fatalf("unexpected min solution: obj=%d x=%d y=%d", sMin.Value(objMin), sMin.Value(xMin), sMin.Value(yMin))
	}
	for i := 1; i < len(minTrace); i++ {
		if minTrace[i] >= minTrace[i-1] {
			t.Fatalf("Minimize trace not strictly decreasing: %v", minTrace)
		}
	}
	if !sawStart || !sawSol || !sawFinish {
		t.Fatalf("missing expected search events: start=%v sol=%v finish=%v", sawStart, sawSol, sawFinish)
	}

	// Maximize.
	sMax, xMax, yMax, objMax := buildModel(nil)
	var maxTrace []int32
	st = sMax.Maximize(objMax, func(sol Solution) {
		maxTrace = append(maxTrace, sol.Value(objMax))
	})
	if st != Satisfiable {
		t.Fatalf("Maximize status = %s, want satisfiable", st)
	}
	if sMax.Value(objMax) != 9 || sMax.Value(xMax)+sMax.Value(yMax) != 9 || sMax.Value(xMax) == sMax.Value(yMax) {
		t.Fatalf("unexpected max solution: obj=%d x=%d y=%d", sMax.Value(objMax), sMax.Value(xMax), sMax.Value(yMax))
	}
	for i := 1; i < len(maxTrace); i++ {
		if maxTrace[i] <= maxTrace[i-1] {
			t.Fatalf("Maximize trace not strictly increasing: %v", maxTrace)
		}
	}
}

func TestSolverDifferential1UIPvsCPIP(t *testing.T) {
	rng := rand.New(rand.NewPCG(2026, 42))

	for trial := range 60 {
		numVars := 4 + rng.IntN(4) // 4..7 vars
		domMax := int32(3 + rng.IntN(4))
		numNogoods := 8 + rng.IntN(16)

		type rawNogood []Predicate
		nogoods := make([]rawNogood, numNogoods)
		for i := range nogoods {
			k := 2 + rng.IntN(4)
			ng := make([]Predicate, k)
			for j := range k {
				dom := DomainID(rng.IntN(numVars))
				val := int32(rng.IntN(int(domMax) + 1))
				kind := PredicateKind(rng.IntN(4))
				ng[j] = NewPredicate(dom, kind, val)
			}
			nogoods[i] = ng
		}

		solveMode := func(useCPIP bool) (Status, Solution) {
			opts := DefaultOptions
			opts.UseCPIP = useCPIP
			opts.InitialRestartConflicts = 8
			opts.RestartConflictsInc = 8
			opts.ConflictBeforeReduce = 15
			opts.ConflictBeforeReduceInc = 15
			s := NewSolver(opts)
			for range numVars {
				s.NewIntVar(0, domMax)
			}
			for _, ng := range nogoods {
				s.AddNogood(ng...)
			}
			return s.Solve(), s.Solution()
		}

		st1UIP, sol1UIP := solveMode(false)
		stCPIP, solCPIP := solveMode(true)
		if st1UIP != stCPIP {
			t.Fatalf("trial %d: 1UIP=%s != CPIP=%s", trial, st1UIP, stCPIP)
		}
		if stCPIP == Satisfiable {
			validateNogoodSolution(t, trial, "1UIP", sol1UIP, nogoods)
			validateNogoodSolution(t, trial, "CPIP", solCPIP, nogoods)
		}
	}
}

func TestSolverHardPHPAlternatingReduceDBAndBudgets(t *testing.T) {
	// PHP(6, 5): 6 pigeons in 5 holes with alternating FirstFail/VSIDS, frequent
	// restarts, and frequent ReduceDB exercises the full CDCL lifecycle.
	var sawRestart, sawReduceDB bool
	opts := DefaultOptions
	opts.InitialRestartConflicts = 8
	opts.RestartConflictsInc = 8
	opts.ConflictBeforeReduce = 15
	opts.ConflictBeforeReduceInc = 15
	opts.OnEvent = func(ev SearchEvent) {
		switch ev.Kind {
		case EventRestart:
			sawRestart = true
		case EventReduceDB:
			sawReduceDB = true
		}
	}
	s := NewSolver(opts)
	pigeons := make([]IntVar, 6)
	for i := range pigeons {
		pigeons[i] = s.NewIntVar(0, 4)
	}
	for i := 0; i < len(pigeons); i++ {
		for j := i + 1; j < len(pigeons); j++ {
			if err := s.AddPropagator(&testNotEqualProp{x: pigeons[i], y: pigeons[j]}); err != nil {
				t.Fatal(err)
			}
		}
	}
	s.SetBrancher(AlternatingBrancher(FirstFailBrancher(pigeons), NewVSIDSBrancher(0.95, true)))

	if st := s.Solve(); st != Unsatisfiable {
		t.Fatalf("PHP(6,5) = %s, want unsatisfiable", st)
	}
	stats := s.Statistics()
	if stats.Conflicts == 0 || stats.LearnedNogoods == 0 || stats.Propagations == 0 {
		t.Fatalf("expected non-zero search stats on PHP(6,5), got %+v", stats)
	}
	if !sawRestart || !sawReduceDB {
		t.Fatalf("expected restart and ReduceDB events on PHP(6,5): restart=%v reduce=%v", sawRestart, sawReduceDB)
	}

	// Verify MaxConflicts budget returns Unknown cleanly.
	budgetOpts := DefaultOptions
	budgetOpts.MaxConflicts = 3
	sBudget := NewSolver(budgetOpts)
	p2 := make([]IntVar, 6)
	for i := range p2 {
		p2[i] = sBudget.NewIntVar(0, 4)
	}
	for i := 0; i < len(p2); i++ {
		for j := i + 1; j < len(p2); j++ {
			if err := sBudget.AddPropagator(&testNotEqualProp{x: p2[i], y: p2[j]}); err != nil {
				t.Fatal(err)
			}
		}
	}
	if st := sBudget.Solve(); st != Unknown {
		t.Fatalf("expected Unknown under MaxConflicts=3 on PHP(6,5), got %s", st)
	}

	// Deep SolveWithAssumptions: PHP(5, 4) gated by assumption [p0 <= 3]..[p4 <= 3]
	// plus an irrelevant variable/assumption so CDCL backtracks across assumption levels.
	sAssump := NewSolver()
	ps := make([]IntVar, 5)
	for i := range ps {
		ps[i] = sAssump.NewIntVar(0, 5)
	}
	extra := sAssump.NewIntVar(0, 5)
	for i := 0; i < len(ps); i++ {
		for j := i + 1; j < len(ps); j++ {
			if err := sAssump.AddPropagator(&testNotEqualProp{x: ps[i], y: ps[j]}); err != nil {
				t.Fatal(err)
			}
		}
	}
	assumps := []Predicate{
		extra.EQ(2),
		ps[0].LE(3),
		ps[1].LE(3),
		ps[2].LE(3),
		ps[3].LE(3),
		ps[4].LE(3),
	}
	st, core := sAssump.SolveWithAssumptions(assumps)
	if st != Unsatisfiable || len(core) == 0 {
		t.Fatalf("expected UNSAT core for gated PHP(5,4), got (%s, %v)", st, core)
	}
	for _, p := range core {
		if p == extra.EQ(2) {
			t.Fatalf("irrelevant assumption %s leaked into core %v", p, core)
		}
	}
	if stCore, _ := sAssump.SolveWithAssumptions(core); stCore != Unsatisfiable {
		t.Fatalf("core %v is not UNSAT (got %s)", core, stCore)
	}
	if sAssump.NumVars() != 6 {
		t.Fatalf("NumVars() = %d, want 6", sAssump.NumVars())
	}

	// Verify custom brancher subset completeness fallback assigns auxiliary vars.
	sAux := NewSolver()
	primary := sAux.NewIntVar(0, 2)
	aux := sAux.NewBoolVar()
	sAux.AddClause(primary.GE(1), aux.True()) // primary == 0 -> aux == true
	sAux.SetBrancher(LexicographicBrancher([]IntVar{primary}))
	if st := sAux.Solve(); st != Satisfiable {
		t.Fatalf("expected SAT with subset brancher, got %s", st)
	}
	if sAux.Value(primary) == 0 && !sAux.BoolValue(aux) {
		t.Fatal("auxiliary variable was not validly assigned")
	}
	if sAux.Solution().NumVars() != 2 {
		t.Fatalf("Solution.NumVars() = %d, want 2", sAux.Solution().NumVars())
	}
}

func validateNogoodSolution[T ~[]Predicate](t *testing.T, trial int, label string, sol Solution, nogoods []T) {
	t.Helper()
	for idx, ng := range nogoods {
		allTrue := true
		for _, p := range ng {
			v := sol.Value(NewIntVar(p.Domain()))
			pv := p.Value()
			var holds bool
			switch p.Kind() {
			case PredGE:
				holds = v >= pv
			case PredLE:
				holds = v <= pv
			case PredEQ:
				holds = v == pv
			case PredNE:
				holds = v != pv
			}
			if !holds {
				allTrue = false
				break
			}
		}
		if allTrue {
			t.Fatalf("trial %d (%s): solution %v violates nogood %d (%v)", trial, label, sol.values, idx, ng)
		}
	}
}

func FuzzSolver(f *testing.F) {
	f.Add([]byte{4, 3, 0, 1, 2, 1, 0, 2, 3, 2, 1, 3, 0, 1, 2, 2})
	f.Add([]byte{5, 4, 1, 2, 3, 0, 2, 3, 0, 1, 3, 0, 1, 2, 4, 1})

	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) < 6 {
			return
		}
		numVars := 2 + int(data[0]%4) // 2..5 variables so brute force stays tiny
		domMax := int32(1 + data[1]%4)
		pos := 2

		var nogoods [][]Predicate
		for pos+3 < len(data) && len(nogoods) < 16 {
			k := 1 + int(data[pos]%4)
			pos++
			if pos+k*2 > len(data) {
				break
			}
			ng := make([]Predicate, k)
			for j := range k {
				b0 := data[pos]
				b1 := data[pos+1]
				pos += 2
				dom := DomainID(int(b0) % numVars)
				kind := PredicateKind((b0 >> 4) & 3)
				val := int32(b1) % (domMax + 1)
				ng[j] = NewPredicate(dom, kind, val)
			}
			nogoods = append(nogoods, ng)
		}

		// Run both 1UIP and CPIP and compare against exact brute-force oracle.
		bruteSAT := bruteForceNogoods(numVars, domMax, nogoods)

		for _, useCPIP := range []bool{false, true} {
			opts := DefaultOptions
			opts.UseCPIP = useCPIP
			opts.InitialRestartConflicts = 4
			opts.RestartConflictsInc = 4
			opts.ConflictBeforeReduce = 8
			opts.ConflictBeforeReduceInc = 8
			s := NewSolver(opts)
			for range numVars {
				s.NewIntVar(0, domMax)
			}
			for _, ng := range nogoods {
				s.AddNogood(ng...)
			}
			st := s.Solve()
			want := Unsatisfiable
			if bruteSAT {
				want = Satisfiable
			}
			if st != want {
				t.Fatalf("useCPIP=%v: got %s, brute-force oracle=%s (vars=%d domMax=%d nogoods=%v)",
					useCPIP, st, want, numVars, domMax, nogoods)
			}
			if st == Satisfiable {
				validateNogoodSolution(t, 0, "fuzz", s.Solution(), nogoods)
			}
		}
	})
}

func TestSolverIncrementalAddAfterSolve(t *testing.T) {
	// Scenario 1: Solve() leaves DL > 0; AddNogood forbidding either the found
	// solution or another value must backtrack to DL 0 cleanly.
	s := NewSolver()
	x := s.NewIntVar(0, 5)
	if st := s.Solve(); st != Satisfiable {
		t.Fatalf("initial Solve() = %s, want satisfiable", st)
	}
	firstVal := s.Value(x)
	otherVal := (firstVal + 1) % 6

	if !s.AddNogood(x.EQ(firstVal)) {
		t.Fatalf("AddNogood(x == %d) falsely marked solver UNSAT", firstVal)
	}
	if !s.AddNogood(x.EQ(otherVal)) {
		t.Fatalf("AddNogood(x == %d) falsely marked solver UNSAT", otherVal)
	}
	if st := s.Solve(); st != Satisfiable {
		t.Fatalf("second Solve() = %s, want satisfiable", st)
	}
	if got := s.Value(x); got == firstVal || got == otherVal {
		t.Fatalf("incremental nogoods lost or corrupted: got x=%d (forbidden: %d, %d)", got, firstVal, otherVal)
	}

	// Scenario 2: AddPropagator after Solve() must initialize at root DL 0 and propagate.
	s2 := NewSolver()
	a := s2.NewIntVar(0, 3)
	b := s2.NewIntVar(0, 3)
	s2.PostRoot(a.EQ(2))
	if st := s2.Solve(); st != Satisfiable {
		t.Fatalf("initial s2.Solve() = %s", st)
	}
	if err := s2.AddPropagator(&testNotEqualProp{x: a, y: b}); err != nil {
		t.Fatalf("AddPropagator after Solve failed: %v", err)
	}
	if err := s2.AddPropagator(&testNotEqualProp{x: b, y: ConstVar(0)}); err != nil {
		t.Fatalf("AddPropagator(b != 0) failed: %v", err)
	}
	if st := s2.Solve(); st != Satisfiable {
		t.Fatalf("s2.Solve() after AddPropagator = %s", st)
	}
	if s2.Value(b) == 2 || s2.Value(b) == 0 {
		t.Fatalf("propagator added after Solve not enforced: a=%d b=%d", s2.Value(a), s2.Value(b))
	}
}

func TestSolverMaximizeAffineObjectivePastMaxVal(t *testing.T) {
	// Scaled objective 2*x has feasible values up to 2*MaxVal (within int32).
	// Maximize must not stop prematurely once the incumbent crosses MaxVal.
	s := NewSolver()
	x := s.NewIntVar(MaxVal-3, MaxVal)
	obj := x.ScaleBy(2)

	if st := s.Maximize(obj, nil); st != Satisfiable {
		t.Fatalf("Maximize = %s, want satisfiable", st)
	}
	want := 2 * MaxVal
	if got := s.Value(obj); got != want {
		t.Fatalf("Maximize(2*x) = %d, want %d", got, want)
	}
}

func TestSolverDisableRestartsFixedSearchOrder(t *testing.T) {
	t.Run("zero_restarts_php", func(t *testing.T) {
		opts := DefaultOptions
		opts.DisableRestarts = true
		opts.InitialRestartConflicts = 2
		opts.RestartConflictsInc = 2
		s := NewSolver(opts)

		pigeons := make([]IntVar, 5)
		for i := range pigeons {
			pigeons[i] = s.NewIntVar(0, 3)
		}
		for i := range pigeons {
			for j := i + 1; j < len(pigeons); j++ {
				if err := s.AddPropagator(&testNotEqualProp{x: pigeons[i], y: pigeons[j]}); err != nil {
					t.Fatal(err)
				}
			}
		}
		if st := s.Solve(); st != Unsatisfiable {
			t.Fatalf("PHP(5,4) = %s, want unsatisfiable", st)
		}
		stats := s.Statistics()
		if stats.Restarts != 0 {
			t.Fatalf("Restarts = %d, want 0", stats.Restarts)
		}
		if stats.Conflicts <= 20 {
			t.Fatalf("expected > 20 conflicts to exercise disabled restarts, got %d", stats.Conflicts)
		}
	})

	edges := [][2]int{{0, 1}, {1, 2}, {2, 3}, {3, 4}, {0, 2}, {1, 3}}
	const numVars = 5
	const domMax = 3
	const sumRHS = 8

	var oracleAll [][numVars]int32
	var cur [numVars]int32
	var dfs func(idx int, sum int32)
	dfs = func(idx int, sum int32) {
		if idx == numVars {
			if sum <= sumRHS {
				oracleAll = append(oracleAll, cur)
			}
			return
		}
		for v := int32(0); v <= domMax; v++ {
			ok := sum+v <= sumRHS
			for _, e := range edges {
				if e[1] == idx && e[0] < idx && cur[e[0]] == v {
					ok = false
					break
				}
			}
			if !ok {
				continue
			}
			cur[idx] = v
			dfs(idx+1, sum+v)
		}
	}
	dfs(0, 0)
	if len(oracleAll) == 0 {
		t.Fatal("oracle found zero solutions")
	}

	type incumbent struct {
		obj  int32
		vals [numVars]int32
	}
	var oracleIncumbents []incumbent
	best := int32(sumRHS + 1)
	for _, sol := range oracleAll {
		var sum int32
		for _, v := range sol {
			sum += v
		}
		if sum < best {
			best = sum
			oracleIncumbents = append(oracleIncumbents, incumbent{obj: sum, vals: sol})
		}
	}

	buildModel := func(useCPIP bool) (*Solver, []IntVar) {
		opts := DefaultOptions
		opts.UseCPIP = useCPIP
		opts.DisableRestarts = true
		opts.InitialRestartConflicts = 2
		opts.RestartConflictsInc = 2
		opts.ConflictBeforeReduce = 8
		opts.ConflictBeforeReduceInc = 8
		s := NewSolver(opts)

		vars := make([]IntVar, numVars)
		for i := range vars {
			vars[i] = s.NewIntVar(0, domMax)
		}
		for _, e := range edges {
			if err := s.AddPropagator(&testNotEqualProp{x: vars[e[0]], y: vars[e[1]]}); err != nil {
				t.Fatal(err)
			}
		}
		if err := s.AddPropagator(&testSumLEProp{xs: vars, rhs: sumRHS}); err != nil {
			t.Fatal(err)
		}
		s.SetBrancher(LexicographicBrancher(vars))
		return s, vars
	}

	for _, useCPIP := range []bool{false, true} {
		t.Run("solve_all_order", func(t *testing.T) {
			s, vars := buildModel(useCPIP)
			var got [][numVars]int32
			st := s.SolveAll(vars, func(sol Solution) bool {
				var row [numVars]int32
				for i, v := range vars {
					row[i] = sol.Value(v)
				}
				got = append(got, row)
				return true
			})
			if st != Satisfiable {
				t.Fatalf("useCPIP=%v SolveAll = %s, want satisfiable", useCPIP, st)
			}
			stats := s.Statistics()
			if stats.Restarts != 0 || stats.Conflicts == 0 {
				t.Fatalf("useCPIP=%v unexpected stats: restarts=%d conflicts=%d", useCPIP, stats.Restarts, stats.Conflicts)
			}
			if !slices.Equal(got, oracleAll) {
				t.Fatalf("useCPIP=%v solution order mismatch:\ngot  (%d): %v\nwant (%d): %v",
					useCPIP, len(got), got, len(oracleAll), oracleAll)
			}
		})

		t.Run("minimize_incumbent_order", func(t *testing.T) {
			s, vars := buildModel(useCPIP)
			obj := s.NewIntVar(0, sumRHS)
			sumTerms := append(slices.Clone(vars), obj.Negate())
			if err := s.AddPropagator(&testSumLEProp{xs: sumTerms, rhs: 0}); err != nil {
				t.Fatal(err)
			}
			var got []incumbent
			st := s.Minimize(obj, func(sol Solution) {
				var row [numVars]int32
				for i, v := range vars {
					row[i] = sol.Value(v)
				}
				got = append(got, incumbent{obj: sol.Value(obj), vals: row})
			})
			if st != Satisfiable {
				t.Fatalf("useCPIP=%v Minimize = %s, want satisfiable", useCPIP, st)
			}
			stats := s.Statistics()
			if stats.Restarts != 0 {
				t.Fatalf("useCPIP=%v Restarts = %d, want 0", useCPIP, stats.Restarts)
			}
			if !slices.Equal(got, oracleIncumbents) {
				t.Fatalf("useCPIP=%v incumbent order mismatch:\ngot:  %v\nwant: %v",
					useCPIP, got, oracleIncumbents)
			}
		})
	}
}

func bruteForceNogoods(numVars int, domMax int32, nogoods [][]Predicate) bool {
	assign := make([]int32, numVars)
	var dfs func(idx int) bool
	dfs = func(idx int) bool {
		if idx == numVars {
			for _, ng := range nogoods {
				allTrue := true
				for _, p := range ng {
					v := assign[p.Domain()]
					pv := p.Value()
					var holds bool
					switch p.Kind() {
					case PredGE:
						holds = v >= pv
					case PredLE:
						holds = v <= pv
					case PredEQ:
						holds = v == pv
					case PredNE:
						holds = v != pv
					}
					if !holds {
						allTrue = false
						break
					}
				}
				if allTrue {
					return false
				}
			}
			return true
		}
		for v := int32(0); v <= domMax; v++ {
			assign[idx] = v
			if dfs(idx + 1) {
				return true
			}
		}
		return false
	}
	return dfs(0)
}
