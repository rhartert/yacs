package propagators

import (
	"slices"

	"github.com/rhartert/yacs/engine"
)

// NotEqual enforces x != y by forward checking: whenever either variable is
// assigned to v, v is removed from the other variable with reason [assigned == v].
type NotEqual struct {
	x        engine.IntVar
	y        engine.IntVar
	sameView bool
	reason   [1]engine.Predicate
}

// NewNotEqual creates a binary disequality propagator enforcing x != y.
func NewNotEqual(x, y engine.IntVar) *NotEqual {
	return &NotEqual{
		x:        x,
		y:        y,
		sameView: sameAffineBasis(x, y),
	}
}

// Priority returns engine.PriorityFast.
func (p *NotEqual) Priority() int {
	return engine.PriorityFast
}

// Init registers assignment watches on non-constant variables.
func (p *NotEqual) Init(ctx *engine.InitContext) error {
	if p.sameView {
		return nil
	}
	ctx.WatchAssign(p.x)
	ctx.WatchAssign(p.y)
	return nil
}

// Propagate removes the assigned value of x from y (and symmetrically).
func (p *NotEqual) Propagate(ctx *engine.PropagationContext) bool {
	if p.sameView {
		if p.x.Offset == p.y.Offset {
			return ctx.Conflict(nil)
		}
		return true
	}

	if ctx.IsAssigned(p.x) {
		v := ctx.Value(p.x)
		if ctx.Contains(p.y, v) {
			p.reason[0] = p.x.EQ(v)
			return ctx.Post(p.y.NE(v), p.reason[:1])
		}
		return true
	}
	if ctx.IsAssigned(p.y) {
		v := ctx.Value(p.y)
		if ctx.Contains(p.x, v) {
			p.reason[0] = p.y.EQ(v)
			return ctx.Post(p.x.NE(v), p.reason[:1])
		}
	}
	return true
}

// AllDifferent enforces pairwise disequality across all variables in vars using
// two phases:
//
//  1. Cascading forward checking: any assigned x_i == v removes v from all x_j (j != i)
//     with explanation [x_i == v].
//  2. Hall-interval bounds consistency via Lopez-Ortiz et al. (2003) in O(n log n)
//     over compressed interval endpoints (independent of domain width):
//     - Hall overload (|H| > u - l + 1): conflict explained by a minimal violating
//     subset H' of size u - l + 2 with lifted bounds ∧_{x ∈ H'} (x >= l ∧ x <= u).
//     - Hall interval (|H| == u - l + 1): for any y ∉ H with l <= lb(y) <= u, posts
//     [y >= u + 1] with lifted reason [y >= l] ∧ ∧_{x ∈ H} (x >= l ∧ x <= u)
//     (and symmetrically [y <= l - 1] on the negated-interval upper-bound pass).
type AllDifferent struct {
	vars         []engine.IntVar
	hasDuplicate bool

	// Reversible sparse-set partition: unfixed[0:fixedCount] holds already-propagated
	// assigned variable indices; unfixed[fixedCount:n] holds active variables.
	unfixed    []int
	fixedCount engine.TrailedInt

	// Reusable scratch buffers for zero steady-state allocations.
	lbs         []int64
	ubs         []int64
	minSorted   []int
	maxSorted   []int
	bounds      []int64
	minRank     []int
	maxRank     []int
	t           []int   // critical-region union-find (leftmost rank of saturated bucket chain)
	h           []int   // Hall-interval union-find (rightmost rank of covering Hall interval)
	d           []int64 // remaining free value slots per bucket
	conflictIdx []int
	reasonBuf   []engine.Predicate
}

// NewAllDifferent creates a global AllDifferent propagator over a copy of vars.
func NewAllDifferent(vars []engine.IntVar) *AllDifferent {
	cp := make([]engine.IntVar, len(vars))
	copy(cp, vars)
	return &AllDifferent{vars: cp}
}

// Priority returns engine.PriorityGlobal.
func (p *AllDifferent) Priority() int {
	return engine.PriorityGlobal
}

// Init registers bounds and assignment watches and allocates reusable scratch buffers.
func (p *AllDifferent) Init(ctx *engine.InitContext) error {
	n := len(p.vars)
	if n <= 1 {
		return nil
	}

	// Detect identical views (x_i == x_j structurally) for immediate root UNSAT.
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			if sameAffineBasis(p.vars[i], p.vars[j]) && p.vars[i].Offset == p.vars[j].Offset {
				p.hasDuplicate = true
				return nil
			}
		}
	}

	for _, v := range p.vars {
		ctx.WatchBounds(v)
		ctx.WatchAssign(v)
	}

	p.unfixed = make([]int, n)
	for i := range n {
		p.unfixed[i] = i
	}
	p.fixedCount = engine.NewTrailedInt(ctx.Trail(), 0)
	if n >= 3 {
		maxBounds := 2*n + 2
		p.lbs = make([]int64, n)
		p.ubs = make([]int64, n)
		p.minSorted = make([]int, n)
		p.maxSorted = make([]int, n)
		p.bounds = make([]int64, 0, maxBounds)
		p.minRank = make([]int, n)
		p.maxRank = make([]int, n)
		p.t = make([]int, maxBounds)
		p.h = make([]int, maxBounds)
		p.d = make([]int64, maxBounds)
		p.conflictIdx = make([]int, 0, n)
	}
	p.reasonBuf = make([]engine.Predicate, 0, 2*n+1)
	return nil
}

// Propagate runs incremental cascading forward checking followed by lower- and
// upper-bound Hall-interval filtering whenever at least two variables remain unfixed.
func (p *AllDifferent) Propagate(ctx *engine.PropagationContext) bool {
	if p.hasDuplicate {
		return ctx.Conflict(nil)
	}
	n := len(p.vars)
	if n <= 1 {
		return true
	}
	remaining, ok := p.propagateForwardChecking(ctx)
	if !ok {
		return false
	}
	if n < 3 || remaining <= 1 {
		return true
	}
	if !p.filterHallBounds(ctx, false) {
		return false
	}
	return p.filterHallBounds(ctx, true)
}

// propagateForwardChecking partitions newly assigned variables out of
// unfixed[fixedCount:n], removes each fixed value from all later peers in
// unfixed (cascading immediately when a peer becomes assigned), and commits the
// updated fixedCount on the reversible trail. Returns remaining unfixed count.
func (p *AllDifferent) propagateForwardChecking(ctx *engine.PropagationContext) (int, bool) {
	n := len(p.vars)
	fc := p.fixedCount.Value()
	queueEnd := fc

	for k := fc; k < n; k++ {
		if ctx.IsAssigned(p.vars[p.unfixed[k]]) {
			p.unfixed[queueEnd], p.unfixed[k] = p.unfixed[k], p.unfixed[queueEnd]
			queueEnd++
		}
	}

	for head := fc; head < queueEnd; head++ {
		i := p.unfixed[head]
		val := ctx.Value(p.vars[i])
		p.reasonBuf = append(p.reasonBuf[:0], p.vars[i].EQ(val))

		for j := head + 1; j < n; j++ {
			peerIdx := p.unfixed[j]
			peer := p.vars[peerIdx]
			if ctx.Contains(peer, val) {
				if !ctx.Post(peer.NE(val), p.reasonBuf) {
					return 0, false
				}
			}
			// Always promote newly assigned peers even when !Contains(peer, val):
			// distinct views sharing a DomainID (e.g. x and x+1) can assign together.
			if j >= queueEnd && ctx.IsAssigned(peer) {
				p.unfixed[queueEnd], p.unfixed[j] = p.unfixed[j], p.unfixed[queueEnd]
				queueEnd++
			}
		}
	}

	if queueEnd > fc {
		p.fixedCount.Set(queueEnd)
	}
	return n - queueEnd, true
}

// filterHallBounds runs one Lopez-Ortiz et al. (2003) sweep to tighten lower
// bounds (negate=false) or upper bounds via negated intervals [-ub, -lb] (negate=true).
//
// Invariant on path-compressed arrays:
//   - t[z] stores the left endpoint rank j of the contiguous saturated region ending
//     at bucket z; d[z] tracks remaining free slots in [bounds[j], bounds[z]).
//   - When d[z] == bounds[z] - bounds[y], [bounds[j], bounds[y]-1] is a maximal Hall
//     interval: h[k] points right to y for all k in [j, y) and h[y] = j - 1 so any
//     later variable with minRank x hitting w = pathMax(h, h[x]) recovers the exact
//     Hall interval [bounds[h[w]+1], bounds[w]-1].
func (p *AllDifferent) filterHallBounds(ctx *engine.PropagationContext, negate bool) bool {
	n := len(p.vars)
	for i, v := range p.vars {
		if !negate {
			p.lbs[i] = int64(ctx.LowerBound(v))
			p.ubs[i] = int64(ctx.UpperBound(v))
		} else {
			p.lbs[i] = -int64(ctx.UpperBound(v))
			p.ubs[i] = -int64(ctx.LowerBound(v))
		}
		p.minSorted[i] = i
		p.maxSorted[i] = i
	}

	sortIndicesAsc(p.minSorted, p.lbs)
	sortIndicesAsc(p.maxSorted, p.ubs)

	nb := p.buildBoundRanks()
	p.t = p.t[:nb+2]
	p.h = p.h[:nb+2]
	p.d = p.d[:nb+2]
	p.t[0] = 0
	p.h[0] = 0
	p.d[0] = 0
	for k := 1; k <= nb+1; k++ {
		p.t[k] = k - 1
		p.h[k] = k - 1
		p.d[k] = p.bounds[k] - p.bounds[k-1]
	}

	for pos := range n {
		vi := p.maxSorted[pos]
		x := p.minRank[vi]
		y := p.maxRank[vi]

		// 1. Allocate one value slot for vi and detect Hall overload.
		z := pathMax(p.t, x+1)
		j := p.t[z]
		p.d[z]--
		if p.d[z] == 0 {
			p.t[z] = z + 1
			z = pathMax(p.t, p.t[z])
			p.t[z] = j
		}
		pathSet(p.t, x+1, z, z)

		if p.d[z] < p.bounds[z]-p.bounds[y] {
			return p.reportHallConflict(ctx, pos, p.bounds[j], p.bounds[y]-1, negate)
		}

		// 2. If vi's lower bound falls inside a prior Hall interval, prune past it.
		if p.h[x] > x {
			w := pathMax(p.h, p.h[x])
			hallLo := p.bounds[p.h[w]+1]
			hallHi := p.bounds[w] - 1
			pathSet(p.h, x, w, w)
			if !p.postHallPruning(ctx, vi, pos, hallLo, hallHi, negate) {
				return false
			}
		}

		// 3. Record newly saturated Hall interval [bounds[j], bounds[y]-1].
		if p.d[z] == p.bounds[z]-p.bounds[y] {
			pathSet(p.h, p.h[y], j-1, y)
			p.h[y] = j - 1
		}
	}
	return true
}

// buildBoundRanks merges sorted {lb_i} and {ub_i + 1} into strictly increasing
// p.bounds[1..nb] with sentinels at 0 and nb+1, populating minRank and maxRank.
func (p *AllDifferent) buildBoundRanks() int {
	n := len(p.vars)
	p.bounds = p.bounds[:1] // reserve index 0 for sentinel
	i, j := 0, 0

	for i < n && j < n {
		loVal := p.lbs[p.minSorted[i]]
		hiVal := p.ubs[p.maxSorted[j]] + 1
		if loVal <= hiVal {
			p.minRank[p.minSorted[i]] = p.pushBoundRank(loVal)
			i++
		} else {
			p.maxRank[p.maxSorted[j]] = p.pushBoundRank(hiVal)
			j++
		}
	}
	for ; i < n; i++ {
		p.minRank[p.minSorted[i]] = p.pushBoundRank(p.lbs[p.minSorted[i]])
	}
	for ; j < n; j++ {
		p.maxRank[p.maxSorted[j]] = p.pushBoundRank(p.ubs[p.maxSorted[j]] + 1)
	}

	nb := len(p.bounds) - 1
	p.bounds[0] = p.bounds[1] - 2
	p.bounds = append(p.bounds, p.bounds[nb]+2)
	return nb
}

func (p *AllDifferent) pushBoundRank(val int64) int {
	if len(p.bounds) == 1 || p.bounds[len(p.bounds)-1] != val {
		p.bounds = append(p.bounds, val)
	}
	return len(p.bounds) - 1
}

// postHallPruning tightens p.vars[vi] past the Hall interval [hallLo, hallHi]
// (in working coordinates) with lifted explanation [y >= l] ∧ ∧_{x ∈ H} (x ∈ [l, u]).
// Relies on p.maxSorted being ordered by ascending ubs to stop once ubs[vk] > hallHi.
func (p *AllDifferent) postHallPruning(
	ctx *engine.PropagationContext,
	vi, pos int,
	hallLo, hallHi int64,
	negate bool,
) bool {
	origL, origU := hallLo, hallHi
	var target engine.Predicate
	if !negate {
		target = varGE64(p.vars[vi], origU+1)
	} else {
		origL, origU = -hallHi, -hallLo
		target = varLE64(p.vars[vi], origL-1)
	}
	if ctx.IsTrue(target) {
		return true
	}

	buf := p.reasonBuf[:0]
	if !negate {
		if origL > int64(ctx.InitLowerBound(p.vars[vi])) {
			buf = append(buf, varGE64(p.vars[vi], origL))
		}
	} else {
		if origU < int64(ctx.InitUpperBound(p.vars[vi])) {
			buf = append(buf, varLE64(p.vars[vi], origU))
		}
	}

	for k := 0; k < pos; k++ {
		vk := p.maxSorted[k]
		if p.ubs[vk] > hallHi {
			break
		}
		if p.lbs[vk] < hallLo {
			continue
		}
		buf = appendIntervalBounds(ctx, buf, p.vars[vk], origL, origU)
	}

	p.reasonBuf = buf
	return ctx.Post(target, buf)
}

// reportHallConflict shrinks an overloaded Hall interval [hallLo, hallHi] to a
// minimal violating suffix [curLo, hallHi] of exact size (hallHi - curLo + 2)
// and records its lifted conflict explanation.
func (p *AllDifferent) reportHallConflict(
	ctx *engine.PropagationContext,
	pos int,
	hallLo, hallHi int64,
	negate bool,
) bool {
	cands := p.conflictIdx[:0]
	for k := 0; k <= pos; k++ {
		vk := p.maxSorted[k]
		if p.lbs[vk] >= hallLo {
			cands = append(cands, vk)
		}
	}
	sortIndicesAsc(cands, p.lbs)
	slices.Reverse(cands)

	limit := len(cands)
	curLo := hallLo
	for m, vk := range cands {
		curLo = p.lbs[vk]
		if int64(m+1) > hallHi-curLo+1 {
			limit = m + 1
			break
		}
	}
	p.conflictIdx = cands

	origL, origU := curLo, hallHi
	if negate {
		origL, origU = -hallHi, -curLo
	}

	buf := p.reasonBuf[:0]
	for _, vk := range cands[:limit] {
		buf = appendIntervalBounds(ctx, buf, p.vars[vk], origL, origU)
	}
	p.reasonBuf = buf
	return ctx.Conflict(buf)
}

func appendIntervalBounds(
	ctx *engine.PropagationContext,
	buf []engine.Predicate,
	v engine.IntVar,
	origL, origU int64,
) []engine.Predicate {
	if origL > int64(ctx.InitLowerBound(v)) {
		buf = append(buf, varGE64(v, origL))
	}
	if origU < int64(ctx.InitUpperBound(v)) {
		buf = append(buf, varLE64(v, origU))
	}
	return buf
}

func pathMax(a []int, i int) int {
	for a[i] > i {
		i = a[i]
	}
	return i
}

func pathSet(a []int, start, end, to int) {
	for start != end {
		next := a[start]
		a[start] = to
		start = next
	}
}

// sortIndicesAsc sorts idx in place by ascending keys[idx[k]] with zero allocations
// (insertion sort for small slices, heapsort for guaranteed O(n log n) worst case).
func sortIndicesAsc(idx []int, keys []int64) {
	n := len(idx)
	if n <= 16 {
		for i := 1; i < n; i++ {
			v := idx[i]
			kv := keys[v]
			j := i - 1
			for j >= 0 && keys[idx[j]] > kv {
				idx[j+1] = idx[j]
				j--
			}
			idx[j+1] = v
		}
		return
	}

	for start := n/2 - 1; start >= 0; start-- {
		siftDownAsc(idx, keys, start, n)
	}
	for end := n - 1; end > 0; end-- {
		idx[0], idx[end] = idx[end], idx[0]
		siftDownAsc(idx, keys, 0, end)
	}
}

func siftDownAsc(idx []int, keys []int64, root, end int) {
	for {
		child := 2*root + 1
		if child >= end {
			return
		}
		if child+1 < end && keys[idx[child+1]] > keys[idx[child]] {
			child++
		}
		if keys[idx[root]] >= keys[idx[child]] {
			return
		}
		idx[root], idx[child] = idx[child], idx[root]
		root = child
	}
}
