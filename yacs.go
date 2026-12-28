// Package yacs provides a high-level modeling facade over YACS's CP-native
// CDCL (Lazy Clause Generation) solver.
package yacs

import (
	"github.com/rhartert/yacs/engine"
	"github.com/rhartert/yacs/propagators"
	"github.com/rhartert/yacs/propagators/cumulative"
)

// Core modeling, search, and telemetry types re-exported from engine and propagators.
type (
	IntVar      = engine.IntVar
	BoolVar     = engine.BoolVar
	Predicate   = engine.Predicate
	Status      = engine.Status
	Options     = engine.Options
	Statistics  = engine.Statistics
	Solution    = engine.Solution
	SearchEvent = engine.SearchEvent
	EventKind   = engine.EventKind
	Brancher    = engine.Brancher
	Task        = cumulative.Task
)

// Solve outcome statuses.
const (
	Unknown       = engine.Unknown
	Satisfiable   = engine.Satisfiable
	Unsatisfiable = engine.Unsatisfiable
)

// Search telemetry event kinds emitted via Options.OnEvent.
const (
	EventStart    = engine.EventStart
	EventProgress = engine.EventProgress
	EventSolution = engine.EventSolution
	EventRestart  = engine.EventRestart
	EventReduceDB = engine.EventReduceDB
	EventFinish   = engine.EventFinish
)

// Constant and sentinel predicates.
const (
	NoPredicate    = engine.NoPredicate
	TruePredicate  = engine.TruePredicate
	FalsePredicate = engine.FalsePredicate
)

// DefaultOptions provides standard CDCL/LCG solver defaults.
var DefaultOptions = engine.DefaultOptions

// ConstVar returns an IntVar representing the constant integer v.
func ConstVar(v int32) IntVar {
	return engine.ConstVar(v)
}

// NewVSIDSBrancher creates a conflict-activity brancher with optional integer
// value-saving.
func NewVSIDSBrancher(decay float64, phaseSaving bool) Brancher {
	return engine.NewVSIDSBrancher(decay, phaseSaving)
}

// NewFirstFailBrancher creates a brancher selecting the unassigned variable in
// vars with the smallest estimated domain size (or all variables if vars is empty).
func NewFirstFailBrancher(vars []IntVar) Brancher {
	return engine.FirstFailBrancher(vars)
}

// NewSmallestMinBrancher creates a brancher selecting the unassigned variable
// in vars with the smallest current lower bound (or all variables if vars is empty).
func NewSmallestMinBrancher(vars []IntVar) Brancher {
	return engine.SmallestMinBrancher(vars)
}

// NewLexicographicBrancher creates a brancher selecting the first unassigned
// variable in vars in slice order (or all variables if vars is empty).
func NewLexicographicBrancher(vars []IntVar) Brancher {
	return engine.LexicographicBrancher(vars)
}

// NewAlternatingBrancher creates a brancher that alternates between primary and
// secondary on each restart while forwarding solver lifecycle hooks to both.
func NewAlternatingBrancher(primary, secondary Brancher) Brancher {
	return engine.AlternatingBrancher(primary, secondary)
}

// Solver models and solves constraint satisfaction and optimization problems
// using YACS's CP-native CDCL engine and explained global propagators.
type Solver struct {
	eng *engine.Solver
}

// NewSolver creates a Solver configured with opts (or DefaultOptions if omitted).
func NewSolver(opts ...Options) *Solver {
	return &Solver{eng: engine.NewSolver(opts...)}
}

// Engine returns the underlying engine.Solver for advanced customization such
// as registering custom propagators.
func (s *Solver) Engine() *engine.Solver {
	return s.eng
}

// NewIntVar creates an integer decision variable with domain [lb, ub].
func (s *Solver) NewIntVar(lb, ub int32) IntVar {
	return s.eng.NewIntVar(lb, ub)
}

// NewBoolVar creates a Boolean decision variable backed by a [0, 1] domain.
func (s *Solver) NewBoolVar() BoolVar {
	return s.eng.NewBoolVar()
}

// NumVars returns the number of underlying integer domains created in s.
func (s *Solver) NumVars() int {
	return s.eng.NumVars()
}

// PostRoot enforces predicate p permanently at decision level 0 and propagates
// to fixpoint. Returns false if p makes the model unsatisfiable.
func (s *Solver) PostRoot(p Predicate) bool {
	return s.eng.PostRoot(p)
}

// AddNogood posts the permanent nogood (preds[0] ∧ ... ∧ preds[k-1] → ⊥).
// Returns false if root unsatisfiability is detected.
func (s *Solver) AddNogood(preds ...Predicate) bool {
	return s.eng.AddNogood(preds...)
}

// AddClause posts the permanent clause (lits[0] ∨ ... ∨ lits[k-1]).
// Returns false if root unsatisfiability is detected.
func (s *Solver) AddClause(lits ...Predicate) bool {
	return s.eng.AddClause(lits...)
}

// AddLinearLE enforces the linear inequality Σ terms[i] <= rhs.
func (s *Solver) AddLinearLE(terms []IntVar, rhs int32) error {
	return s.eng.AddPropagator(propagators.NewLinearLE(terms, rhs))
}

// AddHalfReifiedLinearLE enforces the guarded linear inequality
// guard -> (Σ terms[i] <= rhs).
func (s *Solver) AddHalfReifiedLinearLE(guard Predicate, terms []IntVar, rhs int32) error {
	return s.eng.AddPropagator(propagators.NewHalfReifiedLinearLE(guard, terms, rhs))
}

// AddLinearEQ enforces the linear equality Σ terms[i] == rhs.
func (s *Solver) AddLinearEQ(terms []IntVar, rhs int32) error {
	return propagators.AddLinearEQ(s.eng, terms, rhs)
}

// AddReifiedLE enforces the full reification b <=> (x <= y + offset).
func (s *Solver) AddReifiedLE(b BoolVar, x, y IntVar, offset int32) error {
	return propagators.AddReifiedLE(s.eng, b, x, y, offset)
}

// AddHalfReifiedLE enforces the half-reified inequality guard -> (x <= y + offset).
func (s *Solver) AddHalfReifiedLE(guard Predicate, x, y IntVar, offset int32) error {
	return propagators.AddHalfReifiedLE(s.eng, guard, x, y, offset)
}

// AddReifiedEQ enforces the full reification b <=> (x == y + offset).
func (s *Solver) AddReifiedEQ(b BoolVar, x, y IntVar, offset int32) error {
	return propagators.AddReifiedEQ(s.eng, b, x, y, offset)
}

// AddNotEqual enforces the binary disequality x != y.
func (s *Solver) AddNotEqual(x, y IntVar) error {
	return s.eng.AddPropagator(propagators.NewNotEqual(x, y))
}

// AddAllDiff enforces pairwise disequality across all variables in vars.
func (s *Solver) AddAllDiff(vars []IntVar) error {
	return s.eng.AddPropagator(propagators.NewAllDifferent(vars))
}

// AddCumulative enforces a non-preemptive cumulative resource constraint over
// tasks sharing a resource of given capacity.
func (s *Solver) AddCumulative(tasks []Task, capacity IntVar) error {
	return s.eng.AddPropagator(cumulative.NewTimeTableGHS(tasks, capacity))
}

// AddBoolAnd enforces b <=> (lits[0] ∧ ... ∧ lits[k-1]).
// Returns false if root unsatisfiability is detected.
func (s *Solver) AddBoolAnd(b BoolVar, lits ...Predicate) bool {
	return propagators.AddBoolAnd(s.eng, b, lits...)
}

// AddBoolOr enforces b <=> (lits[0] ∨ ... ∨ lits[k-1]).
// Returns false if root unsatisfiability is detected.
func (s *Solver) AddBoolOr(b BoolVar, lits ...Predicate) bool {
	return propagators.AddBoolOr(s.eng, b, lits...)
}

// SetBrancher installs b as the search brancher (or resets to default VSIDS if nil).
func (s *Solver) SetBrancher(b Brancher) {
	s.eng.SetBrancher(b)
}

// Solve searches for a feasible solution, returning Satisfiable, Unsatisfiable,
// or Unknown if a configured conflict or timeout limit is reached.
func (s *Solver) Solve() Status {
	return s.eng.Solve()
}

// SolveAll enumerates all distinct solutions projected onto vars (or all
// variables if vars is empty), stopping early if onSolution returns false.
func (s *Solver) SolveAll(vars []IntVar, onSolution func(Solution) bool) Status {
	return s.eng.SolveAll(vars, onSolution)
}

// SolveWithAssumptions solves under the temporary assumptions without mutating
// the permanent model. On Unsatisfiable, returns a sound UNSAT core subset of
// assumptions.
func (s *Solver) SolveWithAssumptions(assumptions []Predicate) (Status, []Predicate) {
	return s.eng.SolveWithAssumptions(assumptions)
}

// Minimize finds a solution minimizing obj, invoking onSolution on each
// strictly improving incumbent. Returns Satisfiable once optimality is proved.
func (s *Solver) Minimize(obj IntVar, onSolution func(Solution)) Status {
	return s.eng.Minimize(obj, onSolution)
}

// Maximize finds a solution maximizing obj, invoking onSolution on each
// strictly improving incumbent. Returns Satisfiable once optimality is proved.
func (s *Solver) Maximize(obj IntVar, onSolution func(Solution)) Status {
	return s.eng.Maximize(obj, onSolution)
}

// Statistics returns a snapshot of cumulative search counters.
func (s *Solver) Statistics() Statistics {
	return s.eng.Statistics()
}

// Value returns the assigned value of x in the most recent solution.
func (s *Solver) Value(x IntVar) int32 {
	return s.eng.Value(x)
}

// BoolValue returns the assigned value of b in the most recent solution.
func (s *Solver) BoolValue(b BoolVar) bool {
	return s.eng.BoolValue(b)
}

// Solution returns a copy of the most recently recorded solution.
func (s *Solver) Solution() Solution {
	return s.eng.Solution()
}
