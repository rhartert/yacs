package engine

import "math"

// PredicateID is a dense 0-based identifier assigned to each tracked Predicate
// so NogoodPropagator can index watch lists directly by slice offset.
type PredicateID uint32

// NoPredicateID denotes an untracked or invalid predicate.
const NoPredicateID PredicateID = math.MaxUint32

const (
	minSentinelIdx uint32 = 0
	maxSentinelIdx uint32 = 1
)

// PredicateTracker maps atomic predicates to dense PredicateIDs and efficiently
// detects which tracked predicates become true upon domain updates.
//
// For each variable, tracked threshold values form a sparse doubly-linked list
// ordered strictly ascending between sentinel nodes 0 (-inf) and 1 (+inf).
// A single trailed uint64 packs the variable's frontier (minIdx | maxIdx<<32),
// maintaining the unbreakable invariants across insertions and backtracks:
//
//	nodes[minIdx].value <= lb(x)   and   nodes[maxIdx].value >= ub(x)
type PredicateTracker struct {
	trail    *Trail
	vars     []varTracker
	idToPred []Predicate
	pending  []PredicateID
}

type varTracker struct {
	nodes     []trackedNode
	valToNode map[int32]uint32
	frontier  TrailedUint64ID
}

type trackedNode struct {
	value   int32
	smaller uint32
	greater uint32
	geID    PredicateID
	leID    PredicateID
	eqID    PredicateID
	neID    PredicateID
}

// NewPredicateTracker creates a PredicateTracker sharing trail for reversible
// frontier checkpoints.
func NewPredicateTracker(trail *Trail) *PredicateTracker {
	return &PredicateTracker{
		trail:    trail,
		idToPred: make([]Predicate, 0, 64),
		pending:  make([]PredicateID, 0, 32),
	}
}

// AddVariable registers a new domain variable. Its sentinel node slice is
// allocated lazily on the first Track call for that variable.
func (pt *PredicateTracker) AddVariable() {
	pt.vars = append(pt.vars, varTracker{
		frontier: pt.trail.NewUint64(packFrontier(minSentinelIdx, maxSentinelIdx)),
	})
}

// Track registers p for truth notifications and returns its dense PredicateID.
// If p is already tracked, its existing ID is returned without allocation.
// curLB and curUB are the current domain bounds of p.Domain().
func (pt *PredicateTracker) Track(p Predicate, curLB, curUB int32) PredicateID {
	if p.IsConst() || p == NoPredicate {
		return NoPredicateID
	}
	vt := &pt.vars[p.Domain()]
	val := p.Value()
	if val == math.MinInt32 || val == math.MaxInt32 {
		panic("engine: predicate value collides with tracker sentinel")
	}

	minIdx, maxIdx := unpackFrontier(pt.trail.GetUint64(vt.frontier))
	nodeIdx := vt.getOrInsertNode(val, minIdx, maxIdx)

	// Tighten the current level's frontier when the node already sits behind
	// the active bounds, while leaving prior levels' saved frontiers intact.
	newMin, newMax := minIdx, maxIdx
	if val <= curLB && val > vt.nodes[minIdx].value {
		newMin = nodeIdx
	}
	if val >= curUB && val < vt.nodes[maxIdx].value {
		newMax = nodeIdx
	}
	if newMin != minIdx || newMax != maxIdx {
		pt.trail.SetUint64(vt.frontier, packFrontier(newMin, newMax))
	}

	slot := vt.nodes[nodeIdx].slot(p.Kind())
	if *slot != NoPredicateID {
		return *slot
	}
	id := PredicateID(len(pt.idToPred))
	pt.idToPred = append(pt.idToPred, p)
	*slot = id
	return id
}

// Find returns the PredicateID of p if it is already tracked, or NoPredicateID.
func (pt *PredicateTracker) Find(p Predicate) PredicateID {
	if p.IsConst() || p == NoPredicate {
		return NoPredicateID
	}
	dom := int(p.Domain())
	if dom >= len(pt.vars) {
		return NoPredicateID
	}
	vt := &pt.vars[dom]
	if vt.valToNode == nil {
		return NoPredicateID
	}
	nodeIdx, ok := vt.valToNode[p.Value()]
	if !ok {
		return NoPredicateID
	}
	return *vt.nodes[nodeIdx].slot(p.Kind())
}

// PredicateOf returns the Predicate associated with dense identifier id.
func (pt *PredicateTracker) PredicateOf(id PredicateID) Predicate {
	return pt.idToPred[id]
}

// NumTracked returns the total number of distinct tracked predicates.
func (pt *PredicateTracker) NumTracked() int {
	return len(pt.idToPred)
}

// OnLowerBound advances x's lower frontier from oldLB to newLB (with upper
// bound ub) and queues all tracked predicates that become entailed.
func (pt *PredicateTracker) OnLowerBound(x DomainID, oldLB, newLB, ub int32) {
	if newLB <= oldLB {
		return
	}
	vt := &pt.vars[x]
	if !vt.hasTracked() {
		return
	}

	minIdx, maxIdx := unpackFrontier(pt.trail.GetUint64(vt.frontier))

	// If minIdx was resting on a value in [oldLB, newLB), [x != value] just became true.
	curNode := &vt.nodes[minIdx]
	if curNode.value >= oldLB && curNode.value < newLB {
		pt.emit(curNode.neID)
	}

	// Advance minIdx across all tracked values <= newLB.
	origMin := minIdx
	for {
		nextIdx := vt.nodes[minIdx].greater
		next := &vt.nodes[nextIdx]
		if nextIdx == maxSentinelIdx || next.value > newLB {
			break
		}
		minIdx = nextIdx
		pt.emit(next.geID)
		if next.value < newLB {
			pt.emit(next.neID)
		}
	}

	if newLB == ub && vt.nodes[minIdx].value == newLB {
		pt.emit(vt.nodes[minIdx].eqID)
	}

	if minIdx != origMin {
		pt.trail.SetUint64(vt.frontier, packFrontier(minIdx, maxIdx))
	}
}

// OnUpperBound retreats x's upper frontier from oldUB to newUB (with lower
// bound lb) and queues all tracked predicates that become entailed.
func (pt *PredicateTracker) OnUpperBound(x DomainID, lb, oldUB, newUB int32) {
	if newUB >= oldUB {
		return
	}
	vt := &pt.vars[x]
	if !vt.hasTracked() {
		return
	}

	minIdx, maxIdx := unpackFrontier(pt.trail.GetUint64(vt.frontier))

	// If maxIdx was resting on a value in (newUB, oldUB], [x != value] just became true.
	curNode := &vt.nodes[maxIdx]
	if curNode.value <= oldUB && curNode.value > newUB {
		pt.emit(curNode.neID)
	}

	// Retreat maxIdx across all tracked values >= newUB.
	origMax := maxIdx
	for {
		prevIdx := vt.nodes[maxIdx].smaller
		prev := &vt.nodes[prevIdx]
		if prevIdx == minSentinelIdx || prev.value < newUB {
			break
		}
		maxIdx = prevIdx
		pt.emit(prev.leID)
		if prev.value > newUB {
			pt.emit(prev.neID)
		}
	}

	if lb == newUB && vt.nodes[maxIdx].value == newUB {
		pt.emit(vt.nodes[maxIdx].eqID)
	}

	if maxIdx != origMax {
		pt.trail.SetUint64(vt.frontier, packFrontier(minIdx, maxIdx))
	}
}

// OnHole queues the tracked [x != v] predicate (if any) when interior value v
// is removed from x.
func (pt *PredicateTracker) OnHole(x DomainID, v int32) {
	vt := &pt.vars[x]
	if vt.valToNode == nil {
		return
	}
	if nodeIdx, ok := vt.valToNode[v]; ok {
		pt.emit(vt.nodes[nodeIdx].neID)
	}
}

// HasPending reports whether any triggered PredicateIDs await consumption.
func (pt *PredicateTracker) HasPending() bool {
	return len(pt.pending) > 0
}

// DrainPending appends all queued PredicateIDs to dst and clears the pending queue.
func (pt *PredicateTracker) DrainPending(dst []PredicateID) []PredicateID {
	dst = append(dst, pt.pending...)
	pt.pending = pt.pending[:0]
	return dst
}

// ClearPending discards all queued PredicateIDs (called on backtrack).
func (pt *PredicateTracker) ClearPending() {
	pt.pending = pt.pending[:0]
}

func (pt *PredicateTracker) emit(id PredicateID) {
	if id != NoPredicateID {
		pt.pending = append(pt.pending, id)
	}
}

func (vt *varTracker) hasTracked() bool {
	return len(vt.nodes) > 0
}

// getOrInsertNode returns the node index for val, lazily initializing sentinel
// nodes on first use and walking from the nearest frontier (minIdx or maxIdx).
func (vt *varTracker) getOrInsertNode(val int32, minIdx, maxIdx uint32) uint32 {
	if len(vt.nodes) == 0 {
		vt.nodes = make([]trackedNode, 2, 8)
		vt.nodes[minSentinelIdx] = newTrackedNode(math.MinInt32, minSentinelIdx, maxSentinelIdx)
		vt.nodes[maxSentinelIdx] = newTrackedNode(math.MaxInt32, minSentinelIdx, maxSentinelIdx)
		vt.valToNode = make(map[int32]uint32, 4)
	} else if idx, ok := vt.valToNode[val]; ok {
		return idx
	}

	minVal := vt.nodes[minIdx].value
	maxVal := vt.nodes[maxIdx].value
	var prev uint32
	switch {
	case val < minVal:
		prev = vt.walkBackward(minIdx, val)
	case val > maxVal:
		prev = vt.walkForward(maxIdx, val)
	case int64(val)-int64(minVal) > int64(maxVal)-int64(val):
		prev = vt.walkBackward(maxIdx, val)
	default:
		prev = vt.walkForward(minIdx, val)
	}

	next := vt.nodes[prev].greater
	newIdx := uint32(len(vt.nodes))
	vt.nodes = append(vt.nodes, newTrackedNode(val, prev, next))
	vt.nodes[prev].greater = newIdx
	vt.nodes[next].smaller = newIdx
	vt.valToNode[val] = newIdx
	return newIdx
}

func (vt *varTracker) walkForward(start uint32, val int32) uint32 {
	cur := start
	for vt.nodes[vt.nodes[cur].greater].value < val {
		cur = vt.nodes[cur].greater
	}
	return cur
}

func (vt *varTracker) walkBackward(start uint32, val int32) uint32 {
	cur := start
	for vt.nodes[cur].value > val {
		cur = vt.nodes[cur].smaller
	}
	return cur
}

func newTrackedNode(val int32, smaller, greater uint32) trackedNode {
	return trackedNode{
		value:   val,
		smaller: smaller,
		greater: greater,
		geID:    NoPredicateID,
		leID:    NoPredicateID,
		eqID:    NoPredicateID,
		neID:    NoPredicateID,
	}
}

func (n *trackedNode) slot(kind PredicateKind) *PredicateID {
	switch kind {
	case PredGE:
		return &n.geID
	case PredLE:
		return &n.leID
	case PredEQ:
		return &n.eqID
	default:
		return &n.neID
	}
}

func packFrontier(minIdx, maxIdx uint32) uint64 {
	return uint64(minIdx) | (uint64(maxIdx) << 32)
}

func unpackFrontier(f uint64) (minIdx, maxIdx uint32) {
	return uint32(f), uint32(f >> 32)
}
