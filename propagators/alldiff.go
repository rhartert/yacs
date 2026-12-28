package propagators

import "github.com/rhartert/yacs/engine"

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
	sameView := (x.IsConst() && y.IsConst()) ||
		(!x.IsConst() && !y.IsConst() && x.ID == y.ID && x.Scale == y.Scale)
	return &NotEqual{
		x:        x,
		y:        y,
		sameView: sameView,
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
	vars []engine.IntVar

	// Reusable scratch buffers for zero steady-state allocations.
	fcQueue     []int
	fcQueued    engine.ResetSet
	lbs         []int64
	ubs         []int64
	minSorted   []int
	maxSorted   []int
	bounds      []int64
	minRank     []int
	maxRank     []int
	t           []int
	h           []int
	d           []int64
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

	for _, v := range p.vars {
		ctx.WatchBounds(v)
		ctx.WatchAssign(v)
	}

	p.fcQueue = make([]int, 0, n)
	p.fcQueued = engine.NewResetSet(n)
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

// Propagate runs cascading forward checking followed by lower- and upper-bound
// Hall-interval filtering.
func (p *AllDifferent) Propagate(ctx *engine.PropagationContext) bool {
	n := len(p.vars)
	if n <= 1 {
		return true
	}
	if !p.propagateForwardChecking(ctx) {
		return false
	}
	if n < 3 {
		return true
	}
	if !p.filterHallBounds(ctx, false) {
		return false
	}
	return p.filterHallBounds(ctx, true)
}

// propagateForwardChecking removes each assigned variable's value from all peers,
// cascading immediately whenever a removal fixes another variable.
func (p *AllDifferent) propagateForwardChecking(ctx *engine.PropagationContext) bool {
	p.fcQueue = p.fcQueue[:0]
	p.fcQueued.Clear()

	for i, v := range p.vars {
		if ctx.IsAssigned(v) {
			p.fcQueued.Add(i)
			p.fcQueue = append(p.fcQueue, i)
		}
	}

	for head := 0; head < len(p.fcQueue); head++ {
		i := p.fcQueue[head]
		val := ctx.Value(p.vars[i])
		p.reasonBuf = append(p.reasonBuf[:0], p.vars[i].EQ(val))

		for j, peer := range p.vars {
			if j == i || !ctx.Contains(peer, val) {
				continue
			}
			if !ctx.Post(peer.NE(val), p.reasonBuf) {
				return false
			}
			if ctx.IsAssigned(peer) && !p.fcQueued.Contains(j) {
				p.fcQueued.Add(j)
				p.fcQueue = append(p.fcQueue, j)
			}
		}
	}
	return true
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

		if p.h[x] > x {
			w := pathMax(p.h, p.h[x])
			hallLo := p.bounds[p.h[w]+1]
			hallHi := p.bounds[w] - 1
			pathSet(p.h, x, w, w)
			if !p.postHallPruning(ctx, vi, pos, hallLo, hallHi, negate) {
				return false
			}
		}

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
	var last int64
	hasLast := false

	for i < n && j < n {
		loVal := p.lbs[p.minSorted[i]]
		hiVal := p.ubs[p.maxSorted[j]] + 1
		if loVal <= hiVal {
			if !hasLast || loVal != last {
				p.bounds = append(p.bounds, loVal)
				last = loVal
				hasLast = true
			}
			p.minRank[p.minSorted[i]] = len(p.bounds) - 1
			i++
		} else {
			if !hasLast || hiVal != last {
				p.bounds = append(p.bounds, hiVal)
				last = hiVal
				hasLast = true
			}
			p.maxRank[p.maxSorted[j]] = len(p.bounds) - 1
			j++
		}
	}
	for ; i < n; i++ {
		loVal := p.lbs[p.minSorted[i]]
		if !hasLast || loVal != last {
			p.bounds = append(p.bounds, loVal)
			last = loVal
			hasLast = true
		}
		p.minRank[p.minSorted[i]] = len(p.bounds) - 1
	}
	for ; j < n; j++ {
		hiVal := p.ubs[p.maxSorted[j]] + 1
		if !hasLast || hiVal != last {
			p.bounds = append(p.bounds, hiVal)
			last = hiVal
			hasLast = true
		}
		p.maxRank[p.maxSorted[j]] = len(p.bounds) - 1
	}

	nb := len(p.bounds) - 1
	p.bounds[0] = p.bounds[1] - 2
	p.bounds = append(p.bounds, p.bounds[nb]+2)
	return nb
}

// postHallPruning tightens p.vars[vi] past the Hall interval [hallLo, hallHi]
// (in working coordinates) with lifted explanation [y >= l] ∧ ∧_{x ∈ H} (x ∈ [l, u]).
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
	sortIndicesDesc(cands, p.lbs)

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

// sortIndicesDesc sorts idx in place by descending keys[idx[k]] with zero allocations.
func sortIndicesDesc(idx []int, keys []int64) {
	n := len(idx)
	if n <= 16 {
		for i := 1; i < n; i++ {
			v := idx[i]
			kv := keys[v]
			j := i - 1
			for j >= 0 && keys[idx[j]] < kv {
				idx[j+1] = idx[j]
				j--
			}
			idx[j+1] = v
		}
		return
	}

	for start := n/2 - 1; start >= 0; start-- {
		siftDownDesc(idx, keys, start, n)
	}
	for end := n - 1; end > 0; end-- {
		idx[0], idx[end] = idx[end], idx[0]
		siftDownDesc(idx, keys, 0, end)
	}
}

func siftDownDesc(idx []int, keys []int64, root, end int) {
	for {
		child := 2*root + 1
		if child >= end {
			return
		}
		if child+1 < end && keys[idx[child+1]] < keys[idx[child]] {
			child++
		}
		if keys[idx[root]] <= keys[idx[child]] {
			return
		}
		idx[root], idx[child] = idx[child], idx[root]
		root = child
	}
}
