package cumulative

import (
	"cmp"
	"errors"
	"math"
	"math/bits"
	"slices"

	"github.com/rhartert/yacs/engine"
)

const overloadThetaEmpty int64 = math.MinInt64

// OverloadChecker enforces the global cumulative constraint
//
//	∀ t ∈ Z: Σ_{i : start_i <= t < start_i + dur_i} demand_i <= capacity
//
// using Vilím's O(n log n) Theta-tree overload check over completely contained
// intervals [est_c, lct_k):
//
//   - Tasks are swept in ascending lct order into a flat binary Theta-tree
//     keyed by ascending est to detect energetic overloads and tighten
//     lb(capacity) without requiring mandatory parts.
//   - Capacity lower-bound explanations omit [capacity <= ubCap] because
//     ceil(windowEnergy / (lct_k - est_c)) holds independently of ubCap.
//   - Contradiction explanations drop non-root-entailed tasks whose energy is
//     strictly below excess and spend the remaining slack lifting capacity,
//     task start windows, and variable demands.
type OverloadChecker struct {
	// Hot fields checked on every wakeup and sweep.
	state             []overloadTask
	capacity          engine.IntVar
	constCap          bool
	constDemands      bool
	rootDemandChecked bool
	lastTrailLen      int
	lastSnapshotEpoch uint64
	nextEpoch         uint64
	snapshotEpoch     engine.TrailedUint64
	initCapUB         int64

	// Persistent endpoint permutations refreshed in place for incremental sorting.
	byEst []taskTime
	byLct []taskTime

	// Reusable Theta-tree and explanation scratch buffers (zero steady-state allocs).
	tree      overloadThetaTree
	candTasks []int
	reasonBuf []engine.Predicate

	rawTasks []Task         // consumed in Init and cleared
	debug    *overloadDebug // nil in production; set only by tests
}

// overloadTask packs immutable bounds and per-pass snapshot state into a
// single 64-byte cache line.
type overloadTask struct {
	start     engine.IntVar // 12 bytes
	demand    engine.IntVar // 12 bytes
	dur       int32         // 4 bytes
	initLB    int32         // 4 bytes
	initUB    int32         // 4 bytes
	initDemLB int32         // 4 bytes
	est       int32         // 4 bytes
	dem       int32         // 4 bytes
	lct       int64         // 8 bytes
	posInEst  int32         // 4 bytes
	constDem  bool          // 1 byte
	_         [3]byte       // pad to 64 bytes
}

// overloadThetaTree is a flat 1-indexed binary tree maintaining subtree energy
// sums and envelopes max_{c in subtree} (est0[c]*ubCap + Σ_{j >= c} energy[j]).
type overloadThetaTree struct {
	base      int
	sumEnergy []int64
	envelope  []int64
}

// overloadDebug holds optional test-only explanation-soundness hooks.
type overloadDebug struct {
	checkPost     func(p *OverloadChecker, ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate)
	checkConflict func(p *OverloadChecker, ctx *engine.PropagationContext, reason []engine.Predicate)
}

// NewOverloadChecker creates an O(n log n) Theta-tree cumulative overload
// checker over a copy of tasks.
func NewOverloadChecker(tasks []Task, capacity engine.IntVar) *OverloadChecker {
	cp := make([]Task, len(tasks))
	copy(cp, tasks)
	return &OverloadChecker{
		rawTasks:     cp,
		capacity:     capacity,
		lastTrailLen: -1,
	}
}

// Priority returns engine.PriorityGlobal + 1 so TimeTableGHS drains first.
func (p *OverloadChecker) Priority() int {
	return engine.PriorityGlobal + 1
}

// Init validates task durations, drops inert tasks, registers watches, and
// allocates reusable scratch buffers.
func (p *OverloadChecker) Init(ctx *engine.InitContext) error {
	if err := p.initTasksAndWatches(ctx); err != nil {
		return err
	}
	p.allocScratch(len(p.state))
	return nil
}

// Propagate skips unchanged trail positions, checks single-task demands, and
// runs the O(n log n) Theta-tree sweep over completely contained intervals.
func (p *OverloadChecker) Propagate(ctx *engine.PropagationContext) bool {
	trailLen := ctx.TrailLen()
	if p.lastTrailLen >= 0 &&
		trailLen == p.lastTrailLen &&
		p.snapshotEpoch.Value() == p.lastSnapshotEpoch {
		return true
	}

	if ctx.LowerBound(p.capacity) < 0 {
		if !p.post(ctx, varGE64(p.capacity, 0), nil) {
			return false
		}
	}

	ubCap := int64(ctx.UpperBound(p.capacity))
	if !p.rootDemandChecked {
		if !p.checkSingleTaskDemands(ctx, ubCap) {
			return false
		}
		if p.constCap && p.constDemands {
			p.rootDemandChecked = true
		}
	}

	lbCap := int64(ctx.LowerBound(p.capacity))
	if len(p.state) >= 2 && ubCap > 0 {
		if minEst, shouldSweep := p.snapshotAndSort(ctx, lbCap, ubCap); shouldSweep {
			if !p.sweepThetaTree(ctx, minEst, lbCap, ubCap) {
				return false
			}
		}
	}

	p.recordClean(ctx)
	return true
}

func (p *OverloadChecker) recordClean(ctx *engine.PropagationContext) {
	p.nextEpoch++
	p.snapshotEpoch.Set(p.nextEpoch)
	p.lastSnapshotEpoch = p.nextEpoch
	p.lastTrailLen = ctx.TrailLen()
}

// --- Layer 1: Init and Propagate stage helpers ---

func (p *OverloadChecker) initTasksAndWatches(ctx *engine.InitContext) error {
	active := p.rawTasks[:0]
	for _, t := range p.rawTasks {
		if t.Duration < 0 {
			return errors.New("cumulative: OverloadChecker task duration must be non-negative")
		}
		if t.Duration == 0 || ctx.InitUpperBound(t.Demand) <= 0 {
			continue
		}
		active = append(active, t)
	}

	ctx.WatchUpperBound(p.capacity)
	p.constCap = p.capacity.IsConst()
	p.initCapUB = int64(ctx.InitUpperBound(p.capacity))

	constDemands := true
	state := make([]overloadTask, len(active))
	for i, t := range active {
		ctx.WatchBounds(t.Start)
		ctx.WatchLowerBound(t.Demand)
		constDem := t.Demand.IsConst()
		if !constDem {
			constDemands = false
		}
		initLB := ctx.InitLowerBound(t.Start)
		initUB := ctx.InitUpperBound(t.Start)
		initDemLB := ctx.InitLowerBound(t.Demand)
		state[i] = overloadTask{
			start:     t.Start,
			demand:    t.Demand,
			dur:       t.Duration,
			initLB:    initLB,
			initUB:    initUB,
			initDemLB: initDemLB,
			est:       initLB,
			dem:       max(int32(0), initDemLB),
			lct:       int64(initUB) + int64(t.Duration),
			constDem:  constDem,
		}
	}

	p.state = state
	p.constDemands = constDemands
	p.rawTasks = nil
	p.snapshotEpoch = engine.NewTrailedUint64(ctx.Trail(), 0)
	p.lastSnapshotEpoch = 0
	p.nextEpoch = 0
	p.lastTrailLen = -1
	return nil
}

func (p *OverloadChecker) allocScratch(n int) {
	byEst := make([]taskTime, n)
	byLct := make([]taskTime, n)
	for i := range p.state {
		st := &p.state[i]
		byEst[i] = taskTime{time: int64(st.est), task: int32(i)}
		byLct[i] = taskTime{time: st.lct, task: int32(i)}
	}
	slices.SortFunc(byEst, cmpTaskTimeAsc)
	slices.SortFunc(byLct, cmpTaskTimeAsc)
	for pos, item := range byEst {
		p.state[item.task].posInEst = int32(pos)
	}
	p.byEst = byEst
	p.byLct = byLct

	base := 1
	for base < n {
		base <<= 1
	}
	p.tree = overloadThetaTree{
		base:      base,
		sumEnergy: make([]int64, 2*base),
		envelope:  make([]int64, 2*base),
	}
	p.candTasks = make([]int, 0, n)
	p.reasonBuf = make([]engine.Predicate, 0, 3*n+3)
}

func (p *OverloadChecker) checkSingleTaskDemands(ctx *engine.PropagationContext, ubCap int64) bool {
	lbCap := int64(ctx.LowerBound(p.capacity))
	for i := range p.state {
		st := &p.state[i]
		dem := int64(ctx.LowerBound(st.demand))
		if dem <= 0 {
			continue
		}
		if dem > ubCap {
			slack := dem - ubCap - 1
			buf := p.reasonBuf[:0]
			buf, slack = p.appendLiftedCapacity(buf, ubCap, 1, slack)
			if !st.constDem && dem > int64(st.initDemLB) {
				lifted := dem - min(slack, min(dem-int64(st.initDemLB), dem-1))
				if lifted > int64(st.initDemLB) {
					buf = append(buf, varGE64(st.demand, lifted))
				}
			}
			p.reasonBuf = buf
			return p.conflict(ctx, buf)
		}
		if dem > lbCap {
			buf := p.reasonBuf[:0]
			if !st.constDem && dem > int64(st.initDemLB) {
				buf = append(buf, varGE64(st.demand, dem))
			}
			p.reasonBuf = buf
			if !p.post(ctx, varGE64(p.capacity, dem), buf) {
				return false
			}
			lbCap = int64(ctx.LowerBound(p.capacity))
		}
	}
	return true
}

// snapshotAndSort refreshes task bounds in place, exits early when total
// active demand cannot exceed min(lbCap, ubCap) or envelope arithmetic would
// overflow int64, and incrementally updates byEst/byLct.
func (p *OverloadChecker) snapshotAndSort(ctx *engine.PropagationContext, lbCap, ubCap int64) (minEst int64, ok bool) {
	state := p.state
	var totalDem, totalE int64
	var maxLct int64
	activeCount := 0

	for i := range state {
		st := &state[i]
		est := ctx.LowerBound(st.start)
		lst := ctx.UpperBound(st.start)
		lct := int64(lst) + int64(st.dur)
		dem := int32(0)
		if st.constDem {
			dem = st.dem
		} else {
			dem = max(int32(0), ctx.LowerBound(st.demand))
		}
		st.est = est
		st.lct = lct
		st.dem = dem
		if dem == 0 {
			continue
		}
		if activeCount == 0 {
			minEst = int64(est)
			maxLct = lct
		} else {
			if int64(est) < minEst {
				minEst = int64(est)
			}
			if lct > maxLct {
				maxLct = lct
			}
		}
		activeCount++
		totalDem += int64(dem)
		var fit bool
		totalE, fit = ocAddFitInt64(totalE, int64(st.dur)*int64(dem))
		if !fit {
			return 0, false
		}
	}

	if activeCount < 2 || totalDem <= min(lbCap, ubCap) {
		return 0, false
	}

	// Shift origins by minEst so all envelopes stay in [0, span*ubCap + totalE].
	span := maxLct - minEst
	if span <= 0 {
		return 0, false
	}
	maxOrigin, fit := ocMulFitInt64(span, ubCap)
	if !fit {
		return 0, false
	}
	if _, fit = ocAddFitInt64(maxOrigin, totalE); !fit {
		return 0, false
	}

	byEst := p.byEst
	byLct := p.byLct
	for i := range byEst {
		byEst[i].time = int64(state[byEst[i].task].est)
	}
	for i := range byLct {
		byLct[i].time = state[byLct[i].task].lct
	}
	incrementalSortAsc(byEst)
	incrementalSortAsc(byLct)
	for pos, item := range byEst {
		state[item.task].posInEst = int32(pos)
	}
	return minEst, true
}

func (p *OverloadChecker) sweepThetaTree(ctx *engine.PropagationContext, minEst, lbCap, ubCap int64) bool {
	state := p.state
	byLct := p.byLct
	m := len(byLct)
	p.tree.reset(m)
	dirtyEnd := false

	for step := range m {
		k := int(byLct[step].task)
		windowEnd := byLct[step].time
		st := &state[k]
		if st.dem > 0 {
			est0 := int64(st.est) - minEst
			p.tree.insert(int(st.posInEst), est0*ubCap, int64(st.dur)*int64(st.dem))
			dirtyEnd = true
		}

		if step+1 < m && byLct[step+1].time == windowEnd {
			continue
		}
		if !dirtyEnd {
			continue
		}
		dirtyEnd = false

		env := p.tree.rootEnvelope()
		if lbCap >= ubCap && env <= (windowEnd-minEst)*ubCap {
			continue
		}

		crit := p.tree.maxEventWithEnvelopeGreaterThan(env - 1)
		if crit < 0 {
			continue
		}
		windowStart := int64(state[p.byEst[crit].task].est)
		windowSize := windowEnd - windowStart
		windowEnergy := env - (windowStart-minEst)*ubCap
		newCapLB := ceilDivInt64(windowEnergy, windowSize)
		if newCapLB <= lbCap && newCapLB <= ubCap {
			continue
		}
		if !p.reportThetaHit(ctx, step, crit, windowStart, windowEnd, windowEnergy, newCapLB, ubCap) {
			return false
		}
		lbCap = int64(ctx.LowerBound(p.capacity))
	}
	return true
}

// --- Layer 2: Contradiction reporting and excess-lifted explanations ---

func (p *OverloadChecker) reportThetaHit(
	ctx *engine.PropagationContext,
	step, crit int,
	windowStart, windowEnd, windowEnergy, newCapLB, ubCap int64,
) bool {
	cands := p.candTasks[:0]
	for j := 0; j <= step; j++ {
		t := int(p.byLct[j].task)
		st := &p.state[t]
		if st.dem > 0 && int(st.posInEst) >= crit {
			cands = append(cands, t)
		}
	}
	p.candTasks = cands

	windowSize := windowEnd - windowStart
	if newCapLB > ubCap {
		reason := p.buildEnergyReason(windowStart, windowEnd, true, ubCap, ubCap*windowSize, windowEnergy)
		return p.conflict(ctx, reason)
	}

	// Capacity LB holds independently of ubCap because all collected tasks are
	// forced inside [windowStart, windowEnd).
	capBound := newCapLB - 1
	reason := p.buildEnergyReason(windowStart, windowEnd, false, capBound, capBound*windowSize, windowEnergy)
	return p.post(ctx, varGE64(p.capacity, newCapLB), reason)
}

func (p *OverloadChecker) buildEnergyReason(
	a, b int64,
	includeCap bool,
	capBound, capEnergy, totalW int64,
) []engine.Predicate {
	kept, remExcess := p.selectReasonContributors(a, b, totalW-capEnergy)
	return p.emitEnergyReason(kept, a, b, includeCap, capBound, remExcess-1)
}

func (p *OverloadChecker) selectReasonContributors(a, b, excess int64) ([]int, int64) {
	cands := p.candTasks
	if excess <= 1 {
		return cands, excess
	}
	p.sortReasonContributors(cands, a, b)

	kept := cands[:0]
	for _, k := range cands {
		st := &p.state[k]
		w := int64(st.dur) * int64(st.dem)
		if w < excess {
			excess -= w
			continue
		}
		kept = append(kept, k)
	}
	p.candTasks = kept
	return kept, excess
}

func (p *OverloadChecker) emitEnergyReason(
	kept []int,
	a, b int64,
	includeCap bool,
	capBound, slack int64,
) []engine.Predicate {
	buf := p.reasonBuf[:0]
	if includeCap {
		buf, slack = p.appendLiftedCapacity(buf, capBound, b-a, slack)
	}

	state := p.state
	for _, k := range kept {
		st := &state[k]
		dur := int64(st.dur)
		m := dur
		d := int64(st.dem)

		if slack > 0 && m > 1 {
			needLB := max(int64(0), a+m-dur-int64(st.initLB))
			needUB := max(int64(0), int64(st.initUB)-(b-m))
			usefulR := min(m-1, max(needLB, needUB))
			if usefulR > 0 {
				r := min(usefulR, slack/d)
				m -= r
				slack -= r * d
			}
		}

		if lb := a + m - dur; lb > int64(st.initLB) {
			buf = append(buf, varGE64(st.start, lb))
		}
		if ub := b - m; ub < int64(st.initUB) {
			buf = append(buf, varLE64(st.start, ub))
		}
		buf, slack = p.appendLiftedDemand(buf, k, m, slack)
	}

	p.reasonBuf = buf
	return buf
}

// --- Layer 3: Sorting, predicate lifting, Theta-tree, and overflow helpers ---

// sortReasonContributors places non-root-entailed tasks before root-entailed
// tasks, breaking ties by ascending energy and then task index.
func (p *OverloadChecker) sortReasonContributors(tasks []int, a, b int64) {
	if len(tasks) <= 1 {
		return
	}
	if len(tasks) > 32 {
		p.sortReasonContributorsLarge(tasks, a, b)
		return
	}
	state := p.state
	for i := 1; i < len(tasks); i++ {
		key := tasks[i]
		keyRoot := p.isRootEntailed(key, a, b)
		keySt := &state[key]
		keyW := int64(keySt.dur) * int64(keySt.dem)
		j := i - 1
		for j >= 0 {
			cur := tasks[j]
			curRoot := p.isRootEntailed(cur, a, b)
			if !curRoot && keyRoot {
				break
			}
			if curRoot == keyRoot {
				curSt := &state[cur]
				curW := int64(curSt.dur) * int64(curSt.dem)
				if curW < keyW || (curW == keyW && cur < key) {
					break
				}
			}
			tasks[j+1] = cur
			j--
		}
		tasks[j+1] = key
	}
}

//go:noinline
func (p *OverloadChecker) sortReasonContributorsLarge(tasks []int, a, b int64) {
	state := p.state
	slices.SortFunc(tasks, func(x, y int) int {
		xRoot := p.isRootEntailed(x, a, b)
		yRoot := p.isRootEntailed(y, a, b)
		if xRoot != yRoot {
			if !xRoot {
				return -1
			}
			return 1
		}
		xSt := &state[x]
		ySt := &state[y]
		xW := int64(xSt.dur) * int64(xSt.dem)
		yW := int64(ySt.dur) * int64(ySt.dem)
		if c := cmp.Compare(xW, yW); c != 0 {
			return c
		}
		return cmp.Compare(x, y)
	})
}

func (p *OverloadChecker) isRootEntailed(k int, a, b int64) bool {
	st := &p.state[k]
	return a <= int64(st.initLB) &&
		b-int64(st.dur) >= int64(st.initUB) &&
		(st.constDem || st.dem <= st.initDemLB)
}

func (p *OverloadChecker) appendLiftedCapacity(
	buf []engine.Predicate,
	ubCap, weight, slack int64,
) ([]engine.Predicate, int64) {
	if p.constCap {
		return buf, slack
	}
	cb := ubCap
	if slack >= weight && p.initCapUB > cb {
		relax := min(slack/weight, p.initCapUB-cb)
		cb += relax
		slack -= relax * weight
	}
	if cb < p.initCapUB {
		buf = append(buf, varLE64(p.capacity, cb))
	}
	return buf, slack
}

func (p *OverloadChecker) appendLiftedDemand(
	buf []engine.Predicate,
	idx int,
	ov, slack int64,
) ([]engine.Predicate, int64) {
	st := &p.state[idx]
	if st.constDem {
		return buf, slack
	}
	d := int64(st.dem)
	initLB := int64(st.initDemLB)
	if slack > 0 && d > initLB {
		// Keep lifted demand >= 1 so the task stays strictly contributing.
		maxRelax := min(d-initLB, d-1)
		relax := min(slack/ov, maxRelax)
		d -= relax
		slack -= relax * ov
	}
	if d > initLB {
		buf = append(buf, varGE64(st.demand, d))
	}
	return buf, slack
}

func (p *OverloadChecker) post(ctx *engine.PropagationContext, pred engine.Predicate, reason []engine.Predicate) bool {
	if p.debug != nil && p.debug.checkPost != nil {
		p.debug.checkPost(p, ctx, pred, reason)
	}
	return ctx.Post(pred, reason)
}

func (p *OverloadChecker) conflict(ctx *engine.PropagationContext, reason []engine.Predicate) bool {
	if p.debug != nil && p.debug.checkConflict != nil {
		p.debug.checkConflict(p, ctx, reason)
	}
	return ctx.Conflict(reason)
}

func (t *overloadThetaTree) reset(m int) {
	base := 1
	for base < m {
		base <<= 1
	}
	t.base = base
	size := 2 * base
	clear(t.sumEnergy[:size])
	for i := range size {
		t.envelope[i] = overloadThetaEmpty
	}
}

func (t *overloadThetaTree) insert(pos int, estCap, energy int64) {
	node := t.base + pos
	t.sumEnergy[node] = energy
	t.envelope[node] = estCap + energy
	for node >>= 1; node >= 1; node >>= 1 {
		left := node << 1
		right := left | 1
		t.sumEnergy[node] = t.sumEnergy[left] + t.sumEnergy[right]
		env := t.envelope[right]
		if t.envelope[left] != overloadThetaEmpty {
			leftEnv := t.envelope[left] + t.sumEnergy[right]
			if leftEnv > env {
				env = leftEnv
			}
		}
		t.envelope[node] = env
	}
}

func (t *overloadThetaTree) rootEnvelope() int64 {
	return t.envelope[1]
}

// maxEventWithEnvelopeGreaterThan returns the rightmost leaf index whose
// contribution to the root envelope exceeds threshold, or -1 if none exists.
func (t *overloadThetaTree) maxEventWithEnvelopeGreaterThan(threshold int64) int {
	if t.envelope[1] <= threshold {
		return -1
	}
	node := 1
	for node < t.base {
		left := node << 1
		right := left | 1
		if t.envelope[right] > threshold {
			node = right
		} else {
			threshold -= t.sumEnergy[right]
			node = left
		}
	}
	return node - t.base
}

func ocMulFitInt64(a, b int64) (int64, bool) {
	if a == 0 || b == 0 {
		return 0, true
	}
	if a == math.MinInt64 || b == math.MinInt64 {
		return 0, false
	}
	neg := (a < 0) != (b < 0)
	ua := uint64(a)
	if a < 0 {
		ua = uint64(-a)
	}
	ub := uint64(b)
	if b < 0 {
		ub = uint64(-b)
	}
	hi, lo := bits.Mul64(ua, ub)
	if hi != 0 || lo > math.MaxInt64 {
		return 0, false
	}
	res := int64(lo)
	if neg {
		return -res, true
	}
	return res, true
}

func ocAddFitInt64(a, b int64) (int64, bool) {
	if b > 0 && a > math.MaxInt64-b {
		return 0, false
	}
	if b < 0 && a < math.MinInt64+1-b {
		return 0, false
	}
	return a + b, true
}
