package engine

// Priority levels for propagator scheduling. Priority 0 is reserved for
// NogoodPropagator, which always drains to fixpoint before any CP propagator.
const (
	PriorityNogood = 0
	PriorityFast   = 1
	PriorityGlobal = 2
)

// Propagator represents a constraint propagator with lazy-clause-generation
// explanations. Implementations register domain event watches in Init and
// narrow variable domains (with sound predicate reasons) in Propagate.
type Propagator interface {
	// Init registers domain watches on ctx and validates initial configuration.
	Init(ctx *InitContext) error
	// Propagate enforces the constraint against current domains via ctx.
	// Returns false if a conflict was detected and recorded on ctx.
	Propagate(ctx *PropagationContext) bool
	// Priority returns the scheduling priority bucket (0 is reserved for
	// NogoodPropagator; smaller positive values run earlier).
	Priority() int
}

// InitContext is passed to Propagator.Init to register domain event watches
// and inspect initial variable domains.
type InitContext struct {
	assignments *Assignments
	queue       *propQueue
	propID      int
}

// WatchLowerBound registers the propagator to wake when the lower bound of x
// increases. Negative scales flip the watch to EventUpperBound on x.ID.
func (c *InitContext) WatchLowerBound(x IntVar) {
	if x.IsConst() {
		return
	}
	if x.Scale > 0 {
		c.queue.addWatch(x.ID, EventLowerBound, c.propID)
		return
	}
	c.queue.addWatch(x.ID, EventUpperBound, c.propID)
}

// WatchUpperBound registers the propagator to wake when the upper bound of x
// decreases. Negative scales flip the watch to EventLowerBound on x.ID.
func (c *InitContext) WatchUpperBound(x IntVar) {
	if x.IsConst() {
		return
	}
	if x.Scale > 0 {
		c.queue.addWatch(x.ID, EventUpperBound, c.propID)
		return
	}
	c.queue.addWatch(x.ID, EventLowerBound, c.propID)
}

// WatchBounds registers the propagator to wake on either bound tightening of x.
func (c *InitContext) WatchBounds(x IntVar) {
	if x.IsConst() {
		return
	}
	c.queue.addWatch(x.ID, EventBounds, c.propID)
}

// WatchRemoval registers the propagator to wake when interior values are
// removed from x.
func (c *InitContext) WatchRemoval(x IntVar) {
	if x.IsConst() {
		return
	}
	c.queue.addWatch(x.ID, EventRemoval, c.propID)
}

// WatchAssign registers the propagator to wake when x becomes fixed to a
// single value.
func (c *InitContext) WatchAssign(x IntVar) {
	if x.IsConst() {
		return
	}
	c.queue.addWatch(x.ID, EventAssign, c.propID)
}

// WatchDomain registers the propagator to wake on any event bit in events for
// the underlying domain id.
func (c *InitContext) WatchDomain(id DomainID, events DomainEvent) {
	if id == NoDomain || events == 0 {
		return
	}
	c.queue.addWatch(id, events, c.propID)
}

// LowerBound returns the current lower bound of x.
func (c *InitContext) LowerBound(x IntVar) int32 {
	return c.assignments.VarLowerBound(x)
}

// UpperBound returns the current upper bound of x.
func (c *InitContext) UpperBound(x IntVar) int32 {
	return c.assignments.VarUpperBound(x)
}

// InitLowerBound returns the initial lower bound of x.
func (c *InitContext) InitLowerBound(x IntVar) int32 {
	return c.assignments.VarInitLowerBound(x)
}

// InitUpperBound returns the initial upper bound of x.
func (c *InitContext) InitUpperBound(x IntVar) int32 {
	return c.assignments.VarInitUpperBound(x)
}

// Contains reports whether val is currently in the domain of x.
func (c *InitContext) Contains(x IntVar, val int32) bool {
	return c.assignments.VarContains(x, val)
}

// IsAssigned reports whether x is fixed to a single value.
func (c *InitContext) IsAssigned(x IntVar) bool {
	return c.assignments.VarIsAssigned(x)
}

// Value returns the assigned value of x (valid when IsAssigned(x)).
func (c *InitContext) Value(x IntVar) int32 {
	return c.assignments.VarValue(x)
}

// IsTrue reports whether p is currently entailed.
func (c *InitContext) IsTrue(p Predicate) bool {
	return c.assignments.IsTrue(p)
}

// IsFalse reports whether p is currently falsified.
func (c *InitContext) IsFalse(p Predicate) bool {
	return c.assignments.IsFalse(p)
}

// IsUnknown reports whether p is neither entailed nor falsified.
func (c *InitContext) IsUnknown(p Predicate) bool {
	return c.assignments.IsUnknown(p)
}

// Eval evaluates predicate p under the current domain state.
func (c *InitContext) Eval(p Predicate) TruthValue {
	return c.assignments.Eval(p)
}

// Trail returns the reversible Trail synchronized with the solver's decision levels.
func (c *InitContext) Trail() *Trail {
	return c.assignments.Trail()
}

// DecisionLevel returns the current search decision level.
func (c *InitContext) DecisionLevel() int {
	return c.assignments.DecisionLevel()
}

// PropagationContext provides domain queries, explained predicate posting, and
// conflict reporting to a running Propagator. It owns a reusable conflict
// buffer to avoid per-conflict allocations.
type PropagationContext struct {
	assignments *Assignments
	conflict    []Predicate
	hasConflict bool
}

func newPropagationContext(a *Assignments) PropagationContext {
	return PropagationContext{
		assignments: a,
		conflict:    make([]Predicate, 0, 16),
	}
}

// Post enforces predicate p with eager explanation reason.
// If p is already entailed, Post returns true without modifying state.
// On conflict, Post records the lifted conflict explanation and returns false.
func (c *PropagationContext) Post(p Predicate, reason []Predicate) bool {
	if c.assignments.IsTrue(p) {
		return true
	}
	ref := c.assignments.Reasons().Push(reason)
	ok, conflict := c.assignments.Post(p, ref)
	if !ok {
		c.conflict = append(c.conflict[:0], conflict...)
		c.hasConflict = true
		return false
	}
	return true
}

// Conflict records an explicit conflict explanation (a conjunction of currently
// true predicates that cannot hold simultaneously) and returns false.
func (c *PropagationContext) Conflict(reason []Predicate) bool {
	c.conflict = c.conflict[:0]
	for _, p := range reason {
		if !p.IsTrueConst() {
			c.conflict = append(c.conflict, p)
		}
	}
	c.hasConflict = true
	return false
}

// LowerBound returns the current lower bound of x.
func (c *PropagationContext) LowerBound(x IntVar) int32 {
	return c.assignments.VarLowerBound(x)
}

// UpperBound returns the current upper bound of x.
func (c *PropagationContext) UpperBound(x IntVar) int32 {
	return c.assignments.VarUpperBound(x)
}

// InitLowerBound returns the initial lower bound of x.
func (c *PropagationContext) InitLowerBound(x IntVar) int32 {
	return c.assignments.VarInitLowerBound(x)
}

// InitUpperBound returns the initial upper bound of x.
func (c *PropagationContext) InitUpperBound(x IntVar) int32 {
	return c.assignments.VarInitUpperBound(x)
}

// Contains reports whether val is currently in the domain of x.
func (c *PropagationContext) Contains(x IntVar, val int32) bool {
	return c.assignments.VarContains(x, val)
}

// IsAssigned reports whether x is fixed to a single value.
func (c *PropagationContext) IsAssigned(x IntVar) bool {
	return c.assignments.VarIsAssigned(x)
}

// Value returns the assigned value of x (valid when IsAssigned(x)).
func (c *PropagationContext) Value(x IntVar) int32 {
	return c.assignments.VarValue(x)
}

// IsTrue reports whether p is currently entailed.
func (c *PropagationContext) IsTrue(p Predicate) bool {
	return c.assignments.IsTrue(p)
}

// IsFalse reports whether p is currently falsified.
func (c *PropagationContext) IsFalse(p Predicate) bool {
	return c.assignments.IsFalse(p)
}

// IsUnknown reports whether p is neither entailed nor falsified.
func (c *PropagationContext) IsUnknown(p Predicate) bool {
	return c.assignments.IsUnknown(p)
}

// Eval evaluates predicate p under the current domain state.
func (c *PropagationContext) Eval(p Predicate) TruthValue {
	return c.assignments.Eval(p)
}

// Trail returns the reversible Trail synchronized with the solver's decision levels.
func (c *PropagationContext) Trail() *Trail {
	return c.assignments.Trail()
}

// DecisionLevel returns the current search decision level.
func (c *PropagationContext) DecisionLevel() int {
	return c.assignments.DecisionLevel()
}

func (c *PropagationContext) reset() {
	c.hasConflict = false
	c.conflict = c.conflict[:0]
}

func (c *PropagationContext) conflictSlice() []Predicate {
	return c.conflict
}

// propQueue manages CP propagator watch lists and FIFO priority buckets with
// O(1) enqueue deduplication. It implements DomainObserver so Assignments.Post
// automatically wakes watching propagators. Bucket 0 is reserved for
// NogoodPropagator (drained by Solver before popping from propQueue).
type propQueue struct {
	props      []Propagator
	priorities []int
	watches    [][4][]int // watches[domainID][eventBit] = list of propIDs
	buckets    [][]int
	heads      []int
	inQueue    []bool
	queued     int
}

func newPropQueue() *propQueue {
	return &propQueue{
		buckets: make([][]int, 3),
		heads:   make([]int, 3),
	}
}

// register adds p to the queue at bucket max(1, p.Priority()) and returns its ID.
func (q *propQueue) register(p Propagator) int {
	id := len(q.props)
	prio := p.Priority()
	if prio < 1 {
		prio = 1
	}
	if prio >= len(q.buckets) {
		extra := prio + 1 - len(q.buckets)
		q.buckets = append(q.buckets, make([][]int, extra)...)
		q.heads = append(q.heads, make([]int, extra)...)
	}
	q.props = append(q.props, p)
	q.priorities = append(q.priorities, prio)
	q.inQueue = append(q.inQueue, false)
	return id
}

// OnDomainEvent enqueues all propagators watching any event bit in ev on id.
func (q *propQueue) OnDomainEvent(id DomainID, ev DomainEvent) {
	if int(id) >= len(q.watches) {
		return
	}
	w := &q.watches[id]
	if ev&EventLowerBound != 0 {
		q.enqueueAll(w[0])
	}
	if ev&EventUpperBound != 0 {
		q.enqueueAll(w[1])
	}
	if ev&EventRemoval != 0 {
		q.enqueueAll(w[2])
	}
	if ev&EventAssign != 0 {
		q.enqueueAll(w[3])
	}
}

// enqueue schedules propID in its priority bucket if not already queued.
func (q *propQueue) enqueue(propID int) {
	if q.inQueue[propID] {
		return
	}
	q.inQueue[propID] = true
	prio := q.priorities[propID]
	q.buckets[prio] = append(q.buckets[prio], propID)
	q.queued++
}

// pop removes and returns the next propagator from the highest-priority
// (smallest bucket index) non-empty bucket.
func (q *propQueue) pop() (int, bool) {
	if q.queued == 0 {
		return 0, false
	}
	for prio := 1; prio < len(q.buckets); prio++ {
		head := q.heads[prio]
		bucket := q.buckets[prio]
		if head >= len(bucket) {
			continue
		}
		id := bucket[head]
		head++
		if head == len(bucket) {
			q.buckets[prio] = bucket[:0]
			q.heads[prio] = 0
		} else {
			q.heads[prio] = head
		}
		q.inQueue[id] = false
		q.queued--
		return id, true
	}
	return 0, false
}

// clear empties all buckets and resets inQueue flags in O(queued) time.
func (q *propQueue) clear() {
	if q.queued == 0 {
		return
	}
	for prio := 1; prio < len(q.buckets); prio++ {
		bucket := q.buckets[prio]
		for i := q.heads[prio]; i < len(bucket); i++ {
			q.inQueue[bucket[i]] = false
		}
		q.buckets[prio] = bucket[:0]
		q.heads[prio] = 0
	}
	q.queued = 0
}

func (q *propQueue) propagator(propID int) Propagator {
	return q.props[propID]
}

func (q *propQueue) count() int {
	return len(q.props)
}

func (q *propQueue) addWatch(id DomainID, events DomainEvent, propID int) {
	if int(id) >= len(q.watches) {
		needed := int(id) + 1 - len(q.watches)
		q.watches = append(q.watches, make([][4][]int, needed)...)
	}
	w := &q.watches[id]
	for bit := range 4 {
		if events&(DomainEvent(1)<<bit) == 0 {
			continue
		}
		if !containsInt(w[bit], propID) {
			w[bit] = append(w[bit], propID)
		}
	}
}

func (q *propQueue) enqueueAll(ids []int) {
	for _, propID := range ids {
		q.enqueue(propID)
	}
}

func containsInt(s []int, target int) bool {
	for _, v := range s {
		if v == target {
			return true
		}
	}
	return false
}
