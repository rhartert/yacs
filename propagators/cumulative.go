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
// using the Gay-Hartert-Schaus sweep-line mandatory-part profile with big-step
// pointwise lifted explanations:
//
//   - A task i has a mandatory part [lst_i, earliestEnd_i) whenever dur_i > 0,
//     dem_i > 0, and lst_i = ub(start_i) < lb(start_i) + dur_i = earliestEnd_i.
//   - At any overloaded time point t, task j covering t is explained by the
//     pointwise lifted window [start_j <= t] ∧ [start_j >= t - dur_j + 1]
//     (plus lifted demand and capacity bounds when non-constant).
//   - Big-step lower-bound filtering jumps across an overloaded profile rectangle
//     [r.start, r.end) in steps of up to dur_i using t = min(r.end-1, est+dur_i-1)
//     to post [start_i >= t+1] explained at t (and symmetrically right-to-left
//     using t = max(r.start, lst) to post [start_i <= t-dur_i]).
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

// Propagate builds the mandatory-part profile, checks/tightens capacity, and
// runs left-to-right and right-to-left big-step filtering on task starts.
func (p *TimeTableGHS) Propagate(ctx *engine.PropagationContext) bool {
	if ctx.LowerBound(p.capacity) < 0 {
		if !ctx.Post(varGE64(p.capacity, 0), nil) {
			return false
		}
	}

	maxHeight, peakTime := p.buildProfile(ctx)
	if len(p.profile) == 0 {
		return true
	}

	ubCap := int64(ctx.UpperBound(p.capacity))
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

	if !p.filterLowerBounds(ctx, ubCap) {
		return false
	}
	return p.filterUpperBounds(ctx, ubCap)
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
// lb(start_i) past any overloaded rectangle in big steps of up to dur_i.
func (p *TimeTableGHS) filterLowerBounds(ctx *engine.PropagationContext, ubCap int64) bool {
	for i, task := range p.tasks {
		dem := p.dem[i]
		if dem <= 0 || p.est[i] == p.lst[i] {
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

			effHeight := r.height
			if hasMP && oldLst <= r.start && r.end <= oldEarliestEnd {
				effHeight -= dem
			}
			if effHeight+dem <= ubCap {
				continue
			}

			for est < r.end {
				t := min(r.end-1, est+dur-1)
				reason := p.buildTaskFilterReason(i, t, ubCap, true)
				if !ctx.Post(varGE64(task.Start, t+1), reason) {
					return false
				}
				est = int64(ctx.LowerBound(task.Start))
			}
		}
	}
	return true
}

// filterUpperBounds is the right-to-left symmetric dual of filterLowerBounds,
// pulling ub(start_i) left past any overloaded rectangle in big steps of up to dur_i.
func (p *TimeTableGHS) filterUpperBounds(ctx *engine.PropagationContext, ubCap int64) bool {
	for i, task := range p.tasks {
		dem := p.dem[i]
		if dem <= 0 || p.est[i] == p.lst[i] {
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

			effHeight := r.height
			if hasMP && oldLst <= r.start && r.end <= oldEarliestEnd {
				effHeight -= dem
			}
			if effHeight+dem <= ubCap {
				continue
			}

			for lst+dur > r.start {
				t := max(r.start, lst)
				reason := p.buildTaskFilterReason(i, t, ubCap, false)
				if !ctx.Post(varLE64(task.Start, t-dur), reason) {
					return false
				}
				lst = int64(ctx.UpperBound(task.Start))
			}
		}
	}
	return true
}

// buildOverloadReason builds a minimal pointwise conflict explanation at time t
// where a prefix of mandatory parts covering t already sums above ubCap.
func (p *TimeTableGHS) buildOverloadReason(t, ubCap int64) []engine.Predicate {
	cover, sumDem := p.collectCoveringSubset(-1, t, ubCap)
	slack := sumDem - ubCap - 1

	buf := p.reasonBuf[:0]
	buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
	buf = p.appendCoveringTasks(buf, cover, t, slack)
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
	buf = p.appendCoveringTasks(buf, cover, peakTime, 0)
	p.reasonBuf = buf
	return buf
}

// buildTaskFilterReason explains pushing task i away from time t (either
// [start_i >= t+1] when filterLB is true, or [start_i <= t-dur_i] otherwise)
// using task i's pointwise lifted bound plus a minimal subset of other tasks
// covering t whose demands with task i exceed ubCap.
func (p *TimeTableGHS) buildTaskFilterReason(taskIdx int, t, ubCap int64, filterLB bool) []engine.Predicate {
	demI := p.dem[taskIdx]
	cover, sumOther := p.collectCoveringSubset(taskIdx, t, ubCap-demI)
	slack := sumOther + demI - ubCap - 1

	buf := p.reasonBuf[:0]
	task := p.tasks[taskIdx]
	if filterLB {
		liftedStart := t - int64(task.Duration) + 1
		if liftedStart > p.initStartLB[taskIdx] {
			buf = append(buf, varGE64(task.Start, liftedStart))
		}
	} else if t < p.initStartUB[taskIdx] {
		buf = append(buf, varLE64(task.Start, t))
	}

	buf, slack = p.appendLiftedCapacity(buf, ubCap, slack)
	buf, slack = p.appendLiftedDemand(buf, taskIdx, slack)
	buf = p.appendCoveringTasks(buf, cover, t, slack)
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

func (p *TimeTableGHS) appendCoveringTasks(
	buf []engine.Predicate,
	cover []int,
	t, slack int64,
) []engine.Predicate {
	for _, j := range cover {
		tj := p.tasks[j]
		if t < p.initStartUB[j] {
			buf = append(buf, varLE64(tj.Start, t))
		}
		liftedStart := t - int64(tj.Duration) + 1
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
