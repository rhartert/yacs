package engine

import "testing"

type stubPropagator struct {
	priority int
	initFn   func(ctx *InitContext) error
	propFn   func(ctx *PropagationContext) bool
}

func (p *stubPropagator) Init(ctx *InitContext) error {
	if p.initFn != nil {
		return p.initFn(ctx)
	}
	return nil
}

func (p *stubPropagator) Propagate(ctx *PropagationContext) bool {
	if p.propFn != nil {
		return p.propFn(ctx)
	}
	return true
}

func (p *stubPropagator) Priority() int {
	return p.priority
}

func TestInitContextNegativeScaleWatchFlip(t *testing.T) {
	a := NewAssignments()
	q := newPropQueue()
	a.SetObserver(q)

	xID := a.NewDomain(0, 10)
	x := NewIntVar(xID)
	negX := x.Negate() // -x: LB of negX moves when UB of x moves!

	watchLBProp := &stubPropagator{priority: PriorityFast}
	watchUBProp := &stubPropagator{priority: PriorityFast}
	constProp := &stubPropagator{priority: PriorityFast}

	lbID := q.register(watchLBProp)
	ubID := q.register(watchUBProp)
	constID := q.register(constProp)

	ctxLB := newInitContext(a, q, lbID)
	ctxLB.WatchLowerBound(negX)

	ctxUB := newInitContext(a, q, ubID)
	ctxUB.WatchUpperBound(negX)

	ctxConst := newInitContext(a, q, constID)
	ctxConst.WatchLowerBound(ConstVar(5))
	ctxConst.WatchUpperBound(ConstVar(5))
	ctxConst.WatchBounds(ConstVar(5))
	ctxConst.WatchRemoval(ConstVar(5))
	ctxConst.WatchAssign(ConstVar(5))

	// Tightening x's LB decreases negX's UB -> must wake watchUBProp ONLY.
	if ok, _ := a.Post(PredLowerBound(xID, 3), NoReason); !ok {
		t.Fatal("unexpected conflict posting LB")
	}
	got, ok := q.pop()
	if !ok || got != ubID {
		t.Fatalf("expected watchUBProp (%d) on x LB tightening, got (%d, %v)", ubID, got, ok)
	}
	if _, more := q.pop(); more {
		t.Fatal("unexpected extra propagator queued on x LB tightening")
	}

	// Tightening x's UB increases negX's LB -> must wake watchLBProp ONLY.
	if ok, _ := a.Post(PredUpperBound(xID, 7), NoReason); !ok {
		t.Fatal("unexpected conflict posting UB")
	}
	got, ok = q.pop()
	if !ok || got != lbID {
		t.Fatalf("expected watchLBProp (%d) on x UB tightening, got (%d, %v)", lbID, got, ok)
	}
	if _, more := q.pop(); more {
		t.Fatal("unexpected extra propagator queued on x UB tightening")
	}
}

func TestPropQueuePriorityOrderAndDedup(t *testing.T) {
	a := NewAssignments()
	q := newPropQueue()
	a.SetObserver(q)

	xID := a.NewDomain(0, 10)
	x := NewIntVar(xID)

	pGlobal := q.register(&stubPropagator{priority: PriorityGlobal})
	pFast := q.register(&stubPropagator{priority: PriorityFast})
	pCustom := q.register(&stubPropagator{priority: 5})

	for _, id := range []int{pGlobal, pFast, pCustom} {
		ctx := newInitContext(a, q, id)
		ctx.WatchBounds(x)
		ctx.WatchBounds(x) // duplicate watch must not double-enqueue
	}

	// Fire two bound updates before popping: deduplication keeps each ID once.
	a.Post(PredLowerBound(xID, 2), NoReason)
	a.Post(PredUpperBound(xID, 8), NoReason)

	want := []int{pFast, pGlobal, pCustom}
	for i, w := range want {
		got, ok := q.pop()
		if !ok || got != w {
			t.Fatalf("pop[%d] = (%d, %v), want (%d, true)", i, got, ok, w)
		}
	}
	if _, ok := q.pop(); ok {
		t.Fatal("queue should be empty")
	}

	// Verify clear resets inQueue so subsequent events re-enqueue cleanly.
	a.Post(PredLowerBound(xID, 3), NoReason)
	q.clear()
	if _, ok := q.pop(); ok {
		t.Fatal("queue should be empty after clear")
	}
	a.Post(PredLowerBound(xID, 4), NoReason)
	got, ok := q.pop()
	if !ok || got != pFast {
		t.Fatalf("expected pFast (%d) after clear + new event, got (%d, %v)", pFast, got, ok)
	}
}

func TestPropagationContextPostAndConflict(t *testing.T) {
	a := NewAssignments()
	xID := a.NewDomain(0, 10)
	yID := a.NewDomain(0, 10)
	x, y := NewIntVar(xID), NewIntVar(yID)

	ctx := newPropagationContext(a)
	a.NewDecisionLevel()
	a.PostDecision(y.GE(5))

	// Posting an already-entailed predicate must not grow the reason arena.
	arenaBefore := a.Reasons().ArenaLen()
	if !ctx.Post(x.GE(0), []Predicate{y.GE(5)}) {
		t.Fatal("entailed predicate should succeed")
	}
	if a.Reasons().ArenaLen() != arenaBefore {
		t.Fatal("entailed predicate should not push to ReasonStore")
	}

	// Posting a tightening predicate updates bounds and stores reason.
	if !ctx.Post(x.GE(6), []Predicate{y.GE(5)}) {
		t.Fatal("valid bound tightening should succeed")
	}
	if ctx.LowerBound(x) != 6 {
		t.Fatalf("LB(x) = %d, want 6", ctx.LowerBound(x))
	}

	// Posting a conflicting predicate records lifted conflict and returns false.
	if ctx.Post(x.LE(3), []Predicate{y.GE(5)}) {
		t.Fatal("conflicting predicate should return false")
	}
	conf := ctx.conflictSlice()
	if len(conf) != 2 || conf[0] != y.GE(5) || conf[1] != x.GE(4) {
		t.Fatalf("unexpected lifted conflict: %v", conf)
	}

	// Explicit Conflict drops TruePredicate constants.
	ctx.reset()
	if ctx.Conflict([]Predicate{TruePredicate, y.GE(5), x.GE(6)}) {
		t.Fatal("Conflict must return false")
	}
	conf = ctx.conflictSlice()
	if len(conf) != 2 || conf[0] != y.GE(5) || conf[1] != x.GE(6) {
		t.Fatalf("unexpected explicit conflict: %v", conf)
	}

	// Verify query wrappers on both InitContext and PropagationContext.
	q := newPropQueue()
	id := q.register(&stubPropagator{priority: PriorityFast})
	initCtx := newInitContext(a, q, id)
	initCtx.WatchRemoval(x)
	initCtx.WatchAssign(x)
	initCtx.WatchDomain(y.ID, EventBounds)
	if initCtx.LowerBound(x) != 6 || initCtx.UpperBound(x) != 10 ||
		initCtx.InitLowerBound(x) != 0 || initCtx.InitUpperBound(x) != 10 ||
		!initCtx.Contains(x, 7) || initCtx.IsAssigned(x) ||
		!initCtx.IsTrue(x.GE(6)) || !initCtx.IsFalse(x.LE(5)) || !initCtx.IsUnknown(x.GE(8)) ||
		initCtx.Eval(x.GE(6)) != TruthTrue || initCtx.Trail() != a.Trail() || initCtx.DecisionLevel() != 1 {
		t.Fatal("InitContext query mismatch")
	}
	if ctx.InitLowerBound(x) != 0 || ctx.InitUpperBound(x) != 10 ||
		!ctx.Contains(x, 7) || !ctx.IsTrue(x.GE(6)) || !ctx.IsFalse(x.LE(5)) ||
		!ctx.IsUnknown(x.GE(8)) || ctx.Eval(x.GE(6)) != TruthTrue ||
		ctx.Trail() != a.Trail() || ctx.DecisionLevel() != 1 || ctx.TrailLen() != a.TrailLen() {
		t.Fatal("PropagationContext query mismatch")
	}

	// Verify TrailLen tracks pushes and rewinds on BacktrackTo.
	lenAtDL1 := ctx.TrailLen()
	a.NewDecisionLevel()
	if !ctx.Post(x.GE(8), []Predicate{y.GE(5)}) {
		t.Fatal("valid bound tightening at DL2 should succeed")
	}
	if ctx.TrailLen() != lenAtDL1+1 {
		t.Fatalf("TrailLen after DL2 post = %d, want %d", ctx.TrailLen(), lenAtDL1+1)
	}
	a.BacktrackTo(1)
	if ctx.TrailLen() != lenAtDL1 {
		t.Fatalf("TrailLen after BacktrackTo(1) = %d, want %d", ctx.TrailLen(), lenAtDL1)
	}
}
