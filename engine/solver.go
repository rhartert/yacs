package engine

import (
	"math"
	"time"
)

// Solution is an immutable snapshot of assigned domain values returned by
// Solver once a feasible or optimal assignment is found.
type Solution struct {
	values []int32
}

// Value returns the assigned value of affine view x in this solution.
func (sol Solution) Value(x IntVar) int32 {
	if x.IsConst() {
		return x.Offset
	}
	return int32(int64(x.Scale)*int64(sol.values[x.ID]) + int64(x.Offset))
}

// BoolValue returns the assigned Boolean value of b in this solution.
func (sol Solution) BoolValue(b BoolVar) bool {
	return sol.values[b.ID] != 0
}

// NumVars returns the number of underlying integer domains captured in sol.
func (sol Solution) NumVars() int {
	return len(sol.values)
}

// Solver orchestrates CP-native CDCL (Lazy Clause Generation) search over
// integer domains, explained CP propagators, priority-0 Extended Nogood
// Propagation, 1UIP/CPIP conflict analysis, restarts, and nogood DB reduction.
type Solver struct {
	assignments *Assignments
	nogoods     *NogoodPropagator
	resolver    *ResolutionResolver
	queue       *propQueue
	propCtx     PropagationContext

	brancher      Brancher
	onConflictVar func(DomainID)
	onDecay       func()
	onRestart     func()
	onBacktrack   func(DomainID, int32)
	onNewVar      func(DomainID)

	opts  Options
	stats Statistics

	unsat         bool
	hasSolution   bool
	bestSol       Solution
	hasObjective  bool
	bestObjective int32

	// Search schedule and reusable scratch buffers.
	startTime       time.Time
	restartInterval uint64
	nextRestart     uint64
	reduceInterval  uint64
	nextReduce      uint64
	nextProgress    uint64
	lastRootTrail   int

	clauseBuf    []Predicate
	blockingBuf  []Predicate
	backtrackBuf []savedAssignment
	btSeen       ResetSet
}

// NewSolver creates a new LCG Solver configured with opts (or DefaultOptions
// if omitted). Zero-valued numeric budget/decay fields in opts fall back to
// DefaultOptions.
func NewSolver(opts ...Options) *Solver {
	cfg := resolveOptions(opts...)

	a := NewAssignments()
	q := newPropQueue()
	a.SetObserver(q)

	s := &Solver{
		assignments:     a,
		nogoods:         NewNogoodPropagator(cfg.NogoodDecay),
		resolver:        NewResolutionResolver(),
		queue:           q,
		propCtx:         newPropagationContext(a),
		opts:            cfg,
		restartInterval: cfg.InitialRestartConflicts,
		nextRestart:     cfg.InitialRestartConflicts,
		reduceInterval:  cfg.ConflictBeforeReduce,
		nextReduce:      cfg.ConflictBeforeReduce,
		nextProgress:    progressIntervalConflicts,
		clauseBuf:       make([]Predicate, 0, 16),
		blockingBuf:     make([]Predicate, 0, 16),
		backtrackBuf:    make([]savedAssignment, 0, 32),
	}
	s.stats.AvgConflictLevel = NewEMA(conflictLevelEMADecay)
	s.SetBrancher(NewVSIDSBrancher(cfg.VariableDecay, cfg.PhaseSaving))
	return s
}

// NewIntVar creates a new integer domain variable with bounds [lb, ub].
func (s *Solver) NewIntVar(lb, ub int32) IntVar {
	id := s.assignments.NewDomain(lb, ub)
	if s.onNewVar != nil {
		s.onNewVar(id)
	}
	return NewIntVar(id)
}

// NewBoolVar creates a new [0, 1] Boolean domain variable.
func (s *Solver) NewBoolVar() BoolVar {
	id := s.assignments.NewDomain(0, 1)
	if s.onNewVar != nil {
		s.onNewVar(id)
	}
	return NewBoolVar(id)
}

// NumVars returns the number of underlying integer domains created in s.
func (s *Solver) NumVars() int {
	return s.assignments.NumDomains()
}

// AddPropagator backtracks to root (if needed), initializes p, registers its
// domain watches, and runs root propagation. A root conflict marks the solver
// unsatisfiable without returning a modeling error.
func (s *Solver) AddPropagator(p Propagator) error {
	if s.assignments.DecisionLevel() > 0 {
		s.backtrackTo(0)
	}
	propID := s.queue.register(p)
	initCtx := newInitContext(s.assignments, s.queue, propID)
	if err := p.Init(&initCtx); err != nil {
		return err
	}
	if s.unsat {
		return nil
	}
	s.queue.enqueue(propID)
	if _, ok := s.propagate(); !ok {
		s.unsat = true
	}
	return nil
}

// AddNogood backtracks to root (if needed) and adds a permanent nogood
// (preds[0] ∧ ... ∧ preds[k-1] → ⊥). Returns false if adding the nogood
// detects root unsatisfiability.
func (s *Solver) AddNogood(preds ...Predicate) bool {
	if s.unsat {
		return false
	}
	if s.assignments.DecisionLevel() > 0 {
		s.backtrackTo(0)
	}
	if !s.nogoods.AddPermanent(s.assignments, preds) {
		s.unsat = true
		return false
	}
	if _, ok := s.propagate(); !ok {
		s.unsat = true
		return false
	}
	return true
}

// AddClause adds a permanent clause (lits[0] ∨ ... ∨ lits[k-1]) by negating
// each literal into an equivalent permanent nogood.
func (s *Solver) AddClause(lits ...Predicate) bool {
	s.clauseBuf = s.clauseBuf[:0]
	for _, l := range lits {
		s.clauseBuf = append(s.clauseBuf, l.Not())
	}
	return s.AddNogood(s.clauseBuf...)
}

// PostRoot enforces predicate p permanently at decision level 0 and propagates
// to fixpoint. Returns false if p triggers root unsatisfiability.
func (s *Solver) PostRoot(p Predicate) bool {
	if s.unsat {
		return false
	}
	if s.assignments.DecisionLevel() > 0 {
		s.backtrackTo(0)
	}
	if ok, _ := s.assignments.Post(p, NoReason); !ok {
		s.unsat = true
		return false
	}
	if _, ok := s.propagate(); !ok {
		s.unsat = true
		return false
	}
	return true
}

// SetBrancher installs b as the active search brancher (or resets to the
// default VSIDSBrancher if b is nil) and caches its optional lifecycle hooks.
func (s *Solver) SetBrancher(b Brancher) {
	if b == nil {
		b = NewVSIDSBrancher(s.opts.VariableDecay, s.opts.PhaseSaving)
	}
	s.brancher = b
	s.onConflictVar = nil
	s.onDecay = nil
	s.onRestart = nil
	s.onBacktrack = nil
	s.onNewVar = nil

	if h, ok := b.(ConflictHook); ok {
		s.onConflictVar = h.OnConflictVar
	}
	if h, ok := b.(DecayHook); ok {
		s.onDecay = h.OnDecay
	}
	if h, ok := b.(RestartHook); ok {
		s.onRestart = h.OnRestart
	}
	if h, ok := b.(BacktrackHook); ok {
		s.onBacktrack = h.OnBacktrack
	}
	if h, ok := b.(NewVarHook); ok {
		s.onNewVar = h.OnNewVar
		for i := 0; i < s.assignments.NumDomains(); i++ {
			h.OnNewVar(DomainID(i))
		}
	}
}

// Statistics returns a snapshot of cumulative search counters.
func (s *Solver) Statistics() Statistics {
	s.syncStats()
	return s.stats
}

// Value returns the value of x in the most recent solution (or current
// assignment if Solve has not yet recorded a solution).
func (s *Solver) Value(x IntVar) int32 {
	if s.hasSolution {
		return s.bestSol.Value(x)
	}
	return s.assignments.VarValue(x)
}

// BoolValue returns the Boolean value of b in the most recent solution (or
// current assignment if Solve has not yet recorded a solution).
func (s *Solver) BoolValue(b BoolVar) bool {
	if s.hasSolution {
		return s.bestSol.BoolValue(b)
	}
	return s.assignments.Value(b.ID) != 0
}

// Solution returns a copy of the most recently recorded solution.
func (s *Solver) Solution() Solution {
	if !s.hasSolution {
		return Solution{}
	}
	cp := make([]int32, len(s.bestSol.values))
	copy(cp, s.bestSol.values)
	return Solution{values: cp}
}

// Solve runs the CDCL search loop until a feasible solution is found,
// unsatisfiability is proved, or a configured conflict/timeout limit is reached.
func (s *Solver) Solve() Status {
	s.startTime = time.Now()
	s.hasObjective = false
	s.emitEvent(EventStart, Unknown)

	s.backtrackTo(0)
	status, _ := s.search(nil, nil)

	s.emitEvent(EventFinish, status)
	return status
}

// SolveAll enumerates all distinct solutions projected onto vars (or all
// variables if vars is empty), invoking onSolution for each. After each
// solution, it backtracks to level 0 and posts a blocking nogood
// ∧_i [vars[i] == val_i] → ⊥. Stops early if onSolution returns false.
func (s *Solver) SolveAll(vars []IntVar, onSolution func(Solution) bool) Status {
	s.startTime = time.Now()
	s.hasObjective = false
	s.emitEvent(EventStart, Unknown)

	if s.unsat {
		s.emitEvent(EventFinish, Unsatisfiable)
		return Unsatisfiable
	}

	foundAny := false
	for {
		s.backtrackTo(0)
		status, _ := s.search(nil, nil)
		switch status {
		case Unsatisfiable:
			finalStatus := Unsatisfiable
			if foundAny {
				finalStatus = Satisfiable
			}
			s.emitEvent(EventFinish, finalStatus)
			return finalStatus
		case Unknown:
			s.emitEvent(EventFinish, Unknown)
			return Unknown
		case Satisfiable:
			foundAny = true
			sol := s.Solution()
			if onSolution != nil && !onSolution(sol) {
				s.emitEvent(EventFinish, Satisfiable)
				return Satisfiable
			}
			s.backtrackTo(0)
			s.blockingBuf = s.buildBlockingNogood(vars, sol, s.blockingBuf[:0])
			if !s.AddNogood(s.blockingBuf...) {
				s.emitEvent(EventFinish, Satisfiable)
				return Satisfiable
			}
		}
	}
}

// SolveWithAssumptions solves the model temporarily assuming every predicate in
// assumptions holds. On Unsatisfiable, returns a subset of assumptions forming
// a sound UNSAT core. Always backtracks to decision level 0 before returning,
// retaining all learned nogoods for subsequent incremental solves.
func (s *Solver) SolveWithAssumptions(assumptions []Predicate) (Status, []Predicate) {
	s.startTime = time.Now()
	s.hasObjective = false
	s.emitEvent(EventStart, Unknown)

	s.backtrackTo(0)
	status, core := s.search(assumptions, nil)
	s.backtrackTo(0)

	s.emitEvent(EventFinish, status)
	return status, core
}

// Minimize runs Linear Branch-and-Bound to find a solution minimizing obj,
// invoking onSolution on each strictly improving incumbent while retaining
// learned nogoods across iterations. Returns Satisfiable once optimality is
// proved, Unsatisfiable if no solution exists, or Unknown if stopped by budget
// (preserving the best incumbent found so far in Solution()).
func (s *Solver) Minimize(obj IntVar, onSolution func(Solution)) Status {
	return s.optimize(obj, false, onSolution)
}

// Maximize runs Linear Branch-and-Bound to find a solution maximizing obj.
// See Minimize for exact return status and incumbent retention semantics.
func (s *Solver) Maximize(obj IntVar, onSolution func(Solution)) Status {
	return s.optimize(obj, true, onSolution)
}

func (s *Solver) optimize(obj IntVar, maximize bool, onSolution func(Solution)) Status {
	s.startTime = time.Now()
	s.hasObjective = false
	s.emitEvent(EventStart, Unknown)

	if s.unsat {
		s.emitEvent(EventFinish, Unsatisfiable)
		return Unsatisfiable
	}

	foundAny := false
	for {
		s.backtrackTo(0)
		status, _ := s.search(nil, &obj)
		switch status {
		case Unsatisfiable:
			finalStatus := Unsatisfiable
			if foundAny {
				finalStatus = Satisfiable
			}
			s.emitEvent(EventFinish, finalStatus)
			return finalStatus
		case Unknown:
			s.emitEvent(EventFinish, Unknown)
			return Unknown
		case Satisfiable:
			foundAny = true
			sol := s.Solution()
			val := sol.Value(obj)
			if onSolution != nil {
				onSolution(sol)
			}

			s.backtrackTo(0)
			if !s.tightenObjective(obj, val, maximize) {
				s.emitEvent(EventFinish, Satisfiable)
				return Satisfiable
			}
		}
	}
}

// tightenObjective posts the strict improving bound for the next branch-and-bound
// iteration, returning false if val is already at the int32 extremum or the new
// bound triggers root unsatisfiability.
func (s *Solver) tightenObjective(obj IntVar, val int32, maximize bool) bool {
	if maximize {
		if val == math.MaxInt32 {
			return false
		}
		return s.PostRoot(obj.GE(val + 1))
	}
	if val == math.MinInt32 {
		return false
	}
	return s.PostRoot(obj.LE(val - 1))
}

// search executes the core CDCL search loop, optionally under assumptions and
// tracking obj for EventSolution telemetry.
func (s *Solver) search(assumptions []Predicate, obj *IntVar) (Status, []Predicate) {
	if s.unsat {
		return Unsatisfiable, nil
	}

	assumps := newAssumptionState(assumptions)

	for {
		conflict, ok := s.propagate()
		if !ok {
			done, status, core := s.handleConflict(conflict, &assumps)
			if done {
				return status, core
			}
			continue
		}

		// Simplify root nogoods whenever new level-0 facts were derived.
		if s.assignments.DecisionLevel() == 0 && s.assignments.TrailLen() > s.lastRootTrail {
			s.nogoods.SimplifyAtRoot(s.assignments)
			s.lastRootTrail = s.assignments.TrailLen()
		}

		// Enforce remaining assumptions before free search decisions.
		if assumps.hasRemaining() {
			assump := assumps.peek()
			if s.assignments.IsFalse(assump) {
				core := s.extractDirectAssumptionCore(assump, assumps.set)
				return Unsatisfiable, core
			}
			idx := assumps.consume()
			if s.assignments.IsTrue(assump) {
				continue
			}
			s.assignments.NewDecisionLevel()
			assumps.recordLevel(s.assignments.DecisionLevel(), idx)
			s.assignments.PostDecision(assump)
			continue
		}

		dec, found := s.nextDecision()
		if !found {
			s.stats.Solutions++
			s.bestSol = s.snapshotSolution()
			s.hasSolution = true
			if obj != nil {
				s.hasObjective = true
				s.bestObjective = s.bestSol.Value(*obj)
			}
			s.emitEvent(EventSolution, Unknown)
			return Satisfiable, nil
		}

		if s.stats.Decisions&timeoutCheckDecisionMask == 0 && s.shouldStop() {
			s.backtrackTo(0)
			return Unknown, nil
		}

		s.stats.Decisions++
		s.assignments.NewDecisionLevel()
		if postOK, postConf := s.assignments.PostDecision(dec); !postOK {
			done, status, core := s.handleConflict(postConf, &assumps)
			if done {
				return status, core
			}
		}
	}
}

// propagate drains priority-0 NogoodPropagator to fixpoint before popping each
// CP propagator from propQueue, returning (conflict, false) on first conflict.
func (s *Solver) propagate() ([]Predicate, bool) {
	trailBefore := s.assignments.TrailLen()

	for {
		if s.assignments.Tracker().HasPending() {
			if conflict, ok := s.nogoods.Propagate(s.assignments); !ok {
				s.queue.clear()
				s.recordPropagations(trailBefore)
				return conflict, false
			}
			continue
		}

		propID, ok := s.queue.pop()
		if !ok {
			s.recordPropagations(trailBefore)
			return nil, true
		}
		s.propCtx.reset()
		if !s.queue.propagator(propID).Propagate(&s.propCtx) {
			s.queue.clear()
			s.recordPropagations(trailBefore)
			return s.propCtx.conflictSlice(), false
		}
	}
}

func (s *Solver) recordPropagations(trailBefore int) {
	if delta := s.assignments.TrailLen() - trailBefore; delta > 0 {
		s.stats.Propagations += uint64(delta)
	}
}

// handleConflict analyzes conflict, backtracks non-chronologically, learns the
// derived nogood, decays activities, and checks limits, ReduceDB, and restarts.
func (s *Solver) handleConflict(
	conflict []Predicate,
	assumps *assumptionState,
) (done bool, status Status, core []Predicate) {
	for {
		s.stats.Conflicts++
		curDL := s.assignments.DecisionLevel()
		s.stats.AvgConflictLevel.Add(float64(curDL))

		if curDL == 0 {
			s.unsat = true
			return true, Unsatisfiable, nil
		}
		if curDL <= assumps.activeLevels {
			core = s.resolver.AnalyzeAssumptionsConflict(s.assignments, s.nogoods, conflict, assumps.set)
			return true, Unsatisfiable, core
		}

		learned, btLevel, lbd := s.resolver.Analyze(
			s.assignments,
			s.nogoods,
			conflict,
			s.opts.UseCPIP,
			s.onConflictVar,
		)
		if len(learned) == 0 {
			s.unsat = true
			return true, Unsatisfiable, nil
		}

		s.backtrackTo(btLevel)
		assumps.onBacktrack(btLevel)

		s.stats.LearnedNogoods++
		_, addOK := s.nogoods.AddLearned(s.assignments, learned, lbd)

		s.nogoods.DecayActivities()
		if s.onDecay != nil {
			s.onDecay()
		}

		if s.stats.Conflicts >= s.nextProgress {
			s.nextProgress = s.stats.Conflicts + progressIntervalConflicts
			s.emitEvent(EventProgress, Unknown)
		}

		if !addOK {
			conflict = s.nogoods.LastConflict()
			continue
		}

		if s.shouldStop() {
			s.backtrackTo(0)
			return true, Unknown, nil
		}

		s.maybeReduceDB()
		s.maybeRestart(assumps.activeLevels)
		return false, Unknown, nil
	}
}

func (s *Solver) maybeReduceDB() {
	if s.stats.Conflicts < s.nextReduce {
		return
	}
	s.nogoods.ReduceDB(s.assignments)
	s.reduceInterval += s.opts.ConflictBeforeReduceInc
	s.nextReduce = s.stats.Conflicts + s.reduceInterval
	s.emitEvent(EventReduceDB, Unknown)
}

func (s *Solver) maybeRestart(assumpLevels int) {
	if s.stats.Conflicts < s.nextRestart || s.assignments.DecisionLevel() <= assumpLevels {
		return
	}
	s.backtrackTo(assumpLevels)
	s.stats.Restarts++
	s.restartInterval += s.opts.RestartConflictsInc
	s.nextRestart = s.stats.Conflicts + s.restartInterval
	if s.onRestart != nil {
		s.onRestart()
	}
	if s.assignments.DecisionLevel() == 0 {
		s.nogoods.SimplifyAtRoot(s.assignments)
		s.lastRootTrail = s.assignments.TrailLen()
	}
	s.emitEvent(EventRestart, Unknown)
}

func (s *Solver) extractDirectAssumptionCore(assump Predicate, assumpSet map[Predicate]bool) []Predicate {
	if s.assignments.DecisionLevel() == 0 {
		return []Predicate{assump}
	}
	core := s.resolver.AnalyzeAssumptionsConflict(
		s.assignments,
		s.nogoods,
		[]Predicate{assump.Not()},
		assumpSet,
	)
	for _, p := range core {
		if p == assump {
			return core
		}
	}
	return append(core, assump)
}

func (s *Solver) nextDecision() (Predicate, bool) {
	if dec, ok := s.brancher.NextDecision(s.assignments); ok {
		return dec, true
	}
	// Ensure every domain is assigned even when a custom brancher only targets
	// a subset of decision variables.
	for i := 0; i < s.assignments.NumDomains(); i++ {
		id := DomainID(i)
		if !s.assignments.IsAssigned(id) {
			return PredUpperBound(id, s.assignments.LowerBound(id)), true
		}
	}
	return NoPredicate, false
}

// backtrackTo clears the propagation queue, snapshots currently assigned
// variables touched above level so BacktrackHook can save their values and
// re-insert them into the brancher heap, and unwinds Assignments to level.
func (s *Solver) backtrackTo(level int) {
	curDL := s.assignments.DecisionLevel()
	if level >= curDL {
		return
	}
	s.queue.clear()

	if s.onBacktrack == nil {
		s.assignments.BacktrackTo(level)
		return
	}

	targetPos := s.assignments.DecisionTrailPosAt(level + 1)
	s.backtrackBuf = s.backtrackBuf[:0]
	s.btSeen.Clear()
	for i := s.assignments.TrailLen() - 1; i >= targetPos; i-- {
		dom := s.assignments.TrailEntryAt(i).Pred.Domain()
		if s.btSeen.Contains(int(dom)) {
			continue
		}
		s.btSeen.Add(int(dom))
		if s.assignments.IsAssigned(dom) {
			s.backtrackBuf = append(s.backtrackBuf, savedAssignment{
				id:  dom,
				val: s.assignments.Value(dom),
			})
		}
	}

	s.assignments.BacktrackTo(level)
	for _, sa := range s.backtrackBuf {
		if !s.assignments.IsAssigned(sa.id) {
			s.onBacktrack(sa.id, sa.val)
		}
	}
}

func (s *Solver) buildBlockingNogood(vars []IntVar, sol Solution, dst []Predicate) []Predicate {
	if len(vars) > 0 {
		for _, v := range vars {
			if v.IsConst() {
				continue
			}
			dst = append(dst, v.EQ(sol.Value(v)))
		}
		return dst
	}
	for i := 0; i < s.assignments.NumDomains(); i++ {
		id := DomainID(i)
		dst = append(dst, PredEqual(id, sol.values[id]))
	}
	return dst
}

func (s *Solver) snapshotSolution() Solution {
	n := s.assignments.NumDomains()
	vals := make([]int32, n)
	for i := range n {
		vals[i] = s.assignments.Value(DomainID(i))
	}
	return Solution{values: vals}
}

func (s *Solver) shouldStop() bool {
	if s.opts.MaxConflicts > 0 && int64(s.stats.Conflicts) >= s.opts.MaxConflicts {
		return true
	}
	if s.opts.Timeout > 0 && time.Since(s.startTime) >= s.opts.Timeout {
		return true
	}
	return false
}

func (s *Solver) syncStats() {
	s.stats.RemovedNogoods = s.nogoods.RemovedCount()
	s.stats.TotalCoreLBD = s.nogoods.TotalCoreLBD()
}

func (s *Solver) emitEvent(kind EventKind, status Status) {
	if s.opts.OnEvent == nil {
		return
	}
	s.syncStats()
	s.opts.OnEvent(SearchEvent{
		Kind:             kind,
		Status:           status,
		Elapsed:          time.Since(s.startTime),
		Variables:        s.assignments.NumDomains(),
		Propagators:      s.queue.count(),
		LearnedNogoods:   s.nogoods.NumLearned(),
		CoreNogoods:      s.nogoods.NumCores(),
		Conflicts:        s.stats.Conflicts,
		Propagations:     s.stats.Propagations,
		Decisions:        s.stats.Decisions,
		Restarts:         s.stats.Restarts,
		Solutions:        s.stats.Solutions,
		Objective:        s.bestObjective,
		HasObjective:     s.hasObjective,
		MeanCoreLBD:      s.nogoods.MeanCoreLBD(),
		AvgConflictLevel: s.stats.AvgConflictLevel.Val(),
	})
}

const (
	progressIntervalConflicts uint64 = 1000
	timeoutCheckDecisionMask  uint64 = 255
	conflictLevelEMADecay            = 0.95
)

type savedAssignment struct {
	id  DomainID
	val int32
}

type assumptionState struct {
	list         []Predicate
	set          map[Predicate]bool
	atLevel      []int
	activeLevels int
	nextIdx      int
}

func newAssumptionState(assumptions []Predicate) assumptionState {
	if len(assumptions) == 0 {
		return assumptionState{}
	}
	set := make(map[Predicate]bool, len(assumptions))
	for _, p := range assumptions {
		set[p] = true
	}
	return assumptionState{
		list:    assumptions,
		set:     set,
		atLevel: make([]int, 0, len(assumptions)),
	}
}

func (a *assumptionState) hasRemaining() bool {
	return a.nextIdx < len(a.list)
}

func (a *assumptionState) peek() Predicate {
	return a.list[a.nextIdx]
}

func (a *assumptionState) consume() int {
	idx := a.nextIdx
	a.nextIdx++
	return idx
}

func (a *assumptionState) recordLevel(dl, assumpIdx int) {
	a.activeLevels = dl
	a.atLevel = append(a.atLevel[:dl-1], assumpIdx)
}

func (a *assumptionState) onBacktrack(btLevel int) {
	if btLevel >= a.activeLevels {
		return
	}
	a.activeLevels = btLevel
	a.atLevel = a.atLevel[:btLevel]
	if btLevel == 0 {
		a.nextIdx = 0
		return
	}
	a.nextIdx = a.atLevel[btLevel-1] + 1
}

func resolveOptions(opts ...Options) Options {
	if len(opts) == 0 {
		return DefaultOptions
	}
	cfg := opts[0]
	if cfg.VariableDecay <= 0 || cfg.VariableDecay >= 1 {
		cfg.VariableDecay = DefaultOptions.VariableDecay
	}
	if cfg.NogoodDecay <= 0 || cfg.NogoodDecay >= 1 {
		cfg.NogoodDecay = DefaultOptions.NogoodDecay
	}
	if cfg.ConflictBeforeReduce == 0 {
		cfg.ConflictBeforeReduce = DefaultOptions.ConflictBeforeReduce
	}
	if cfg.ConflictBeforeReduceInc == 0 {
		cfg.ConflictBeforeReduceInc = DefaultOptions.ConflictBeforeReduceInc
	}
	if cfg.InitialRestartConflicts == 0 {
		cfg.InitialRestartConflicts = DefaultOptions.InitialRestartConflicts
	}
	return cfg
}
