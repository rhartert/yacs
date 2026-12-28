package propagators

import (
	"errors"

	"github.com/rhartert/yacs/engine"
)

// Task describes a single non-preemptive resource-consuming activity for
// cumulative scheduling: it occupies Demand units of resource over [Start, Start + Duration).
// Demands are assumed non-negative; Duration must be >= 0.
type Task struct {
	Start    engine.IntVar
	Duration int32
	Demand   engine.IntVar
}

// TimeTableGHS enforces the global cumulative constraint
//
//	∀ t ∈ Z: Σ_{i : start_i <= t < start_i + dur_i} demand_i <= capacity
//
// using the Gay-Hartert-Schaus sweep-line mandatory-part profile with O(1)
// lifted interval explanations:
//
//   - A task i has a mandatory part [lst_i, earliestEnd_i) whenever dur_i > 0,
//     dem_i > 0, and lst_i = ub(start_i) < lb(start_i) + dur_i = earliestEnd_i.
//   - At any overloaded time point t, task j covering t is explained by the
//     pointwise lifted window [start_j <= t] ∧ [start_j >= t - dur_j + 1]
//     (plus lifted demand and capacity bounds when non-constant).
//   - Lower-bound filtering jumps directly past each overloaded profile
//     rectangle [r.start, r.end) in a single O(1) step, posting [start_i >= r.end]
//     explained over [lo, hi) = [min(r.end-1, est+dur_i-1), r.end) where every
//     covering task j occupies all of [lo, hi) (and symmetrically right-to-left
//     posting [start_i <= r.start-dur_i] explained over [r.start, max(r.start, lst)+1)).
type TimeTableGHS struct {
	tasks    []Task
	capacity engine.IntVar

	// Cached immutable initial bounds for omitting root-entailed predicates
	// and bounding capacity/demand slack lifting.
	initStartLB []int64
	initStartUB []int64
	initDemLB   []int64
	initCapUB   int64

	// Reusable per-Propagate scratch buffers (zero steady-state allocations).
	est         []int64
	lst         []int64
	earliestEnd []int64
	dem         []int64
	mpTasks     []int
	events      []sweepEvent
	profile     []profileRect
	coverBuf    []int
	reasonBuf   []engine.Predicate
}

type sweepEvent struct {
	time  int64
	delta int64
}

type profileRect struct {
	start  int64
	end    int64
	height int64
}

// NewTimeTableGHS creates a cumulative timetable propagator over a copy of tasks.
func NewTimeTableGHS(tasks []Task, capacity engine.IntVar) *TimeTableGHS {
	cp := make([]Task, len(tasks))
	copy(cp, tasks)
	return &TimeTableGHS{
		tasks:    cp,
		capacity: capacity,
	}
}

// Priority returns engine.PriorityGlobal.
func (p *TimeTableGHS) Priority() int {
	return engine.PriorityGlobal
}

// Init validates task durations, filters out inert zero-duration or
// non-positive-demand tasks, registers watches, and allocates scratch buffers.
func (p *TimeTableGHS) Init(ctx *engine.InitContext) error {
	active := p.tasks[:0]
	for _, t := range p.tasks {
		if t.Duration < 0 {
			return errors.New("propagators: TimeTableGHS task duration must be non-negative")
		}
		if t.Duration == 0 || ctx.InitUpperBound(t.Demand) <= 0 {
			continue
		}
		active = append(active, t)
	}
	p.tasks = active

	ctx.WatchUpperBound(p.capacity)
	p.initCapUB = int64(ctx.InitUpperBound(p.capacity))

	n := len(p.tasks)
	p.initStartLB = make([]int64, n)
	p.initStartUB = make([]int64, n)
	p.initDemLB = make([]int64, n)
	for i, t := range p.tasks {
		ctx.WatchBounds(t.Start)
		ctx.WatchLowerBound(t.Demand)
		p.initStartLB[i] = int64(ctx.InitLowerBound(t.Start))
		p.initStartUB[i] = int64(ctx.InitUpperBound(t.Start))
		p.initDemLB[i] = int64(ctx.InitLowerBound(t.Demand))
	}

	p.est = make([]int64, n)
	p.lst = make([]int64, n)
	p.earliestEnd = make([]int64, n)
	p.dem = make([]int64, n)
	p.mpTasks = make([]int, 0, n)
	p.events = make([]sweepEvent, 0, 2*n)
	p.profile = make([]profileRect, 0, 2*n)
	p.coverBuf = make([]int, 0, n)
	p.reasonBuf = make([]engine.Predicate, 0, 3*n+3)
	return nil
}

// Propagate checks single-task demand bounds, builds the mandatory-part profile,
// checks/tightens peak capacity, and runs left-to-right and right-to-left O(1)
// interval-jump filtering on task starts.
func (p *TimeTableGHS) Propagate(ctx *engine.PropagationContext) bool {
	if ctx.LowerBound(p.capacity) < 0 {
		if !ctx.Post(varGE64(p.capacity, 0), nil) {
			return false
		}
	}

	maxHeight, peakTime := p.buildProfile(ctx)

	ubCap := int64(ctx.UpperBound(p.capacity))
	if !p.checkSingleTaskDemands(ctx, ubCap) {
		return false
	}

	if len(p.profile) == 0 {
		return true
	}

	if maxHeight > ubCap {
		reason := p.buildOverloadReason(peakTime, ubCap)
		return ctx.Conflict(reason)
	}

	if maxHeight > int64(ctx.LowerBound(p.capacity)) {
		reason := p.buildPeakReason(peakTime)
		if !ctx.Post(varGE64(p.capacity, maxHeight), reason) {
			return false
		}
	}

	if !p.filterLowerBounds(ctx, maxHeight, ubCap) {
		return false
	}
	return p.filterUpperBounds(ctx, maxHeight, ubCap)
}

// checkSingleTaskDemands catches individual task demand overloads (dem_i > ubCap)
// and tightens lb(capacity) >= dem_i even when no task has a mandatory part yet,
// since every active task (dur >= 1) executes at t = start_i.
func (p *TimeTableGHS) checkSingleTaskDemands(ctx *engine.PropagationContext, ubCap int64) bool {
	lbCap := int64(ctx.LowerBound(p.capacity))
	for i, task := range p.tasks {
		dem := p.dem[i]
		if dem <= 0 {
			continue
		}
		if dem > ubCap {
			slack := dem - ubCap - 1
			buf := p.reasonBuf[:0]
			buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
			buf, _ = p.appendLiftedDemand(buf, i, slack)
			p.reasonBuf = buf
			return ctx.Conflict(buf)
		}
		if dem > lbCap {
			buf := p.reasonBuf[:0]
			if !task.Demand.IsConst() && dem > p.initDemLB[i] {
				buf = append(buf, varGE64(task.Demand, dem))
			}
			p.reasonBuf = buf
			if !ctx.Post(varGE64(p.capacity, dem), buf) {
				return false
			}
			lbCap = int64(ctx.LowerBound(p.capacity))
		}
	}
	return true
}

// buildProfile computes mandatory parts [lst_i, earliestEnd_i) and sweeps
// sorted events into disjoint positive-height rectangles, returning (maxHeight, peakTime).
func (p *TimeTableGHS) buildProfile(ctx *engine.PropagationContext) (maxHeight, peakTime int64) {
	p.mpTasks = p.mpTasks[:0]
	p.events = p.events[:0]
	p.profile = p.profile[:0]

	for i, t := range p.tasks {
		est := int64(ctx.LowerBound(t.Start))
		lst := int64(ctx.UpperBound(t.Start))
		earliestEnd := est + int64(t.Duration)
		dem := int64(ctx.LowerBound(t.Demand))

		p.est[i] = est
		p.lst[i] = lst
		p.earliestEnd[i] = earliestEnd
		p.dem[i] = dem

		if dem > 0 && lst < earliestEnd {
			p.mpTasks = append(p.mpTasks, i)
			p.events = append(p.events,
				sweepEvent{time: lst, delta: dem},
				sweepEvent{time: earliestEnd, delta: -dem},
			)
		}
	}

	if len(p.events) == 0 {
		return 0, 0
	}

	sortSweepEvents(p.events)

	var curHeight int64
	for i := 0; i < len(p.events); {
		t := p.events[i].time
		for i < len(p.events) && p.events[i].time == t {
			curHeight += p.events[i].delta
			i++
		}
		if i < len(p.events) && curHeight > 0 {
			nextT := p.events[i].time
			p.profile = append(p.profile, profileRect{
				start:  t,
				end:    nextT,
				height: curHeight,
			})
			if curHeight > maxHeight {
				maxHeight = curHeight
				peakTime = t
			}
		}
	}
	return maxHeight, peakTime
}

// filterLowerBounds sweeps left-to-right per unfixed active task, jumping
// lb(start_i) past each overloaded rectangle in a single O(1) lifted step.
func (p *TimeTableGHS) filterLowerBounds(ctx *engine.PropagationContext, maxHeight, ubCap int64) bool {
	for i, task := range p.tasks {
		dem := p.dem[i]
		if dem <= 0 || p.est[i] == p.lst[i] || maxHeight+dem <= ubCap {
			continue
		}

		est := int64(ctx.LowerBound(task.Start))
		dur := int64(task.Duration)
		oldLst, oldEarliestEnd := p.lst[i], p.earliestEnd[i]
		hasMP := oldLst < oldEarliestEnd

		k := firstRectEndingAfter(p.profile, est)
		for ; k < len(p.profile); k++ {
			r := p.profile[k]
			if r.start >= est+dur {
				break
			}
			if r.end <= est {
				continue
			}

			// Exact because p.profile splits at every mandatory-part boundary, so
			// task i's mandatory part either covers r completely or is disjoint.
			effHeight := r.height
			if hasMP && oldLst <= r.start && r.end <= oldEarliestEnd {
				effHeight -= dem
			}
			if effHeight+dem <= ubCap {
				continue
			}

			// Every covering task j occupies all of [lo, hi) ⊆ [r.start, r.end),
			// ruling out start_i ∈ [lo-dur+1, r.end-1] in a single step independent
			// of rectangle width (reduces to pointwise at r.end-1 when est+dur >= r.end).
			lo := min(r.end-1, est+dur-1)
			hi := r.end
			reason := p.buildTaskFilterReason(i, lo, hi, ubCap, true)
			if !ctx.Post(varGE64(task.Start, r.end), reason) {
				return false
			}
			est = int64(ctx.LowerBound(task.Start))
		}
	}
	return true
}

// filterUpperBounds is the right-to-left symmetric dual of filterLowerBounds,
// pulling ub(start_i) left past each overloaded rectangle in a single O(1) step.
func (p *TimeTableGHS) filterUpperBounds(ctx *engine.PropagationContext, maxHeight, ubCap int64) bool {
	for i, task := range p.tasks {
		dem := p.dem[i]
		if dem <= 0 || p.est[i] == p.lst[i] || maxHeight+dem <= ubCap {
			continue
		}

		lst := int64(ctx.UpperBound(task.Start))
		dur := int64(task.Duration)
		oldLst, oldEarliestEnd := p.lst[i], p.earliestEnd[i]
		hasMP := oldLst < oldEarliestEnd

		k := lastRectStartingBefore(p.profile, lst+dur)
		for ; k >= 0; k-- {
			r := p.profile[k]
			if r.end <= lst {
				break
			}
			if r.start >= lst+dur {
				continue
			}

			// Exact because p.profile splits at every mandatory-part boundary, so
			// task i's mandatory part either covers r completely or is disjoint.
			effHeight := r.height
			if hasMP && oldLst <= r.start && r.end <= oldEarliestEnd {
				effHeight -= dem
			}
			if effHeight+dem <= ubCap {
				continue
			}

			// Every covering task j occupies all of [lo, hi) ⊆ [r.start, r.end),
			// ruling out start_i ∈ [r.start-dur+1, hi-1] in a single step.
			lo := r.start
			hi := max(r.start, lst) + 1
			reason := p.buildTaskFilterReason(i, lo, hi, ubCap, false)
			if !ctx.Post(varLE64(task.Start, r.start-dur), reason) {
				return false
			}
			lst = int64(ctx.UpperBound(task.Start))
		}
	}
	return true
}

// buildOverloadReason builds a minimal pointwise conflict explanation at time t
// where a prefix of mandatory parts covering t already sums above ubCap.
func (p *TimeTableGHS) buildOverloadReason(t, ubCap int64) []engine.Predicate {
	cover, sumDem := p.collectCoveringSubset(excludeNone, t, ubCap)
	slack := sumDem - ubCap - 1

	buf := p.reasonBuf[:0]
	buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
	buf = p.appendCoveringTasks(buf, cover, t, t+1, slack)
	p.reasonBuf = buf
	return buf
}

// buildPeakReason explains [capacity >= maxHeight] using all mandatory parts
// covering peakTime.
func (p *TimeTableGHS) buildPeakReason(peakTime int64) []engine.Predicate {
	cover := p.coverBuf[:0]
	for _, j := range p.mpTasks {
		if p.lst[j] <= peakTime && peakTime < p.earliestEnd[j] {
			cover = append(cover, j)
		}
	}
	p.coverBuf = cover

	buf := p.reasonBuf[:0]
	buf = p.appendCoveringTasks(buf, cover, peakTime, peakTime+1, 0)
	p.reasonBuf = buf
	return buf
}

// buildTaskFilterReason explains pushing task i past overloaded sub-interval
// [lo, hi) (either [start_i >= hi] when filterLB is true, or
// [start_i <= lo - dur_i] otherwise) using task i's lifted bound plus a minimal
// subset of other tasks covering all of [lo, hi) whose demands with task i exceed ubCap.
func (p *TimeTableGHS) buildTaskFilterReason(taskIdx int, lo, hi, ubCap int64, filterLB bool) []engine.Predicate {
	demI := p.dem[taskIdx]
	cover, sumOther := p.collectCoveringSubset(taskIdx, lo, ubCap-demI)
	slack := sumOther + demI - ubCap - 1

	buf := p.reasonBuf[:0]
	task := p.tasks[taskIdx]
	if filterLB {
		liftedStart := lo - int64(task.Duration) + 1
		if liftedStart > p.initStartLB[taskIdx] {
			buf = append(buf, varGE64(task.Start, liftedStart))
		}
	} else if hi-1 < p.initStartUB[taskIdx] {
		buf = append(buf, varLE64(task.Start, hi-1))
	}

	buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
	buf, slack = p.appendLiftedDemand(buf, taskIdx, slack)
	buf = p.appendCoveringTasks(buf, cover, lo, hi, slack)
	p.reasonBuf = buf
	return buf
}

// collectCoveringSubset gathers a minimal prefix of mandatory-part tasks
// (excluding excludeIdx) covering time t whose demands strictly exceed threshold.
func (p *TimeTableGHS) collectCoveringSubset(excludeIdx int, t, threshold int64) ([]int, int64) {
	cover := p.coverBuf[:0]
	var acc int64
	for _, j := range p.mpTasks {
		if j == excludeIdx {
			continue
		}
		if p.lst[j] <= t && t < p.earliestEnd[j] {
			cover = append(cover, j)
			acc += p.dem[j]
			if acc > threshold {
				break
			}
		}
	}
	p.coverBuf = cover
	return cover, acc
}

func (p *TimeTableGHS) appendLiftedCapacity(
	buf []engine.Predicate,
	ubCap, slack int64,
) ([]engine.Predicate, int64) {
	if p.capacity.IsConst() {
		return buf, slack
	}
	capBound := ubCap
	if slack > 0 && p.initCapUB > ubCap {
		relax := min(slack, p.initCapUB-ubCap)
		capBound += relax
		slack -= relax
	}
	if capBound < p.initCapUB {
		buf = append(buf, varLE64(p.capacity, capBound))
	}
	return buf, slack
}

func (p *TimeTableGHS) appendLiftedDemand(
	buf []engine.Predicate,
	idx int,
	slack int64,
) ([]engine.Predicate, int64) {
	task := p.tasks[idx]
	if task.Demand.IsConst() {
		return buf, slack
	}
	lifted := p.dem[idx]
	initLB := p.initDemLB[idx]
	if slack > 0 && lifted > initLB {
		// Keep lifted demand >= 1 so the task remains strictly contributing.
		maxRelax := min(lifted-initLB, lifted-1)
		relax := min(slack, maxRelax)
		lifted -= relax
		slack -= relax
	}
	if lifted > initLB {
		buf = append(buf, varGE64(task.Demand, lifted))
	}
	return buf, slack
}

// appendCoveringTasks appends lifted bounds asserting that each task in cover
// occupies the entire half-open interval [lo, hi) (with [lo, lo+1) pointwise).
func (p *TimeTableGHS) appendCoveringTasks(
	buf []engine.Predicate,
	cover []int,
	lo, hi, slack int64,
) []engine.Predicate {
	for _, j := range cover {
		tj := p.tasks[j]
		if lo < p.initStartUB[j] {
			buf = append(buf, varLE64(tj.Start, lo))
		}
		liftedStart := hi - int64(tj.Duration)
		if liftedStart > p.initStartLB[j] {
			buf = append(buf, varGE64(tj.Start, liftedStart))
		}
		buf, slack = p.appendLiftedDemand(buf, j, slack)
	}
	return buf
}

// firstRectEndingAfter returns the smallest index k with profile[k].end > t.
func firstRectEndingAfter(profile []profileRect, t int64) int {
	lo, hi := 0, len(profile)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if profile[mid].end > t {
			hi = mid
		} else {
			lo = mid + 1
		}
	}
	return lo
}

// lastRectStartingBefore returns the largest index k with profile[k].start < t
// (or -1 if all rectangles start at or after t).
func lastRectStartingBefore(profile []profileRect, t int64) int {
	lo, hi := 0, len(profile)
	for lo < hi {
		mid := int(uint(lo+hi) >> 1)
		if profile[mid].start < t {
			lo = mid + 1
		} else {
			hi = mid
		}
	}
	return lo - 1
}

// sortSweepEvents sorts events in place by ascending time with zero allocations.
func sortSweepEvents(ev []sweepEvent) {
	n := len(ev)
	if n <= 16 {
		for i := 1; i < n; i++ {
			cur := ev[i]
			j := i - 1
			for j >= 0 && ev[j].time > cur.time {
				ev[j+1] = ev[j]
				j--
			}
			ev[j+1] = cur
		}
		return
	}

	for start := n/2 - 1; start >= 0; start-- {
		siftDownEvents(ev, start, n)
	}
	for end := n - 1; end > 0; end-- {
		ev[0], ev[end] = ev[end], ev[0]
		siftDownEvents(ev, 0, end)
	}
}

func siftDownEvents(ev []sweepEvent, root, end int) {
	for {
		child := 2*root + 1
		if child >= end {
			return
		}
		if child+1 < end && ev[child+1].time > ev[child].time {
			child++
		}
		if ev[root].time >= ev[child].time {
			return
		}
		ev[root], ev[child] = ev[child], ev[root]
		root = child
	}
}
