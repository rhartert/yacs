package engine

import (
	"math"
	"math/rand"
	"testing"
)

func TestPredicateTrackerEdgeCases(t *testing.T) {
	tr := NewTrail()
	pt := NewPredicateTracker(tr)
	pt.AddVariable()

	x := DomainID(0)
	if pt.Track(TruePredicate, 0, 10) != NoPredicateID {
		t.Fatalf("Track(TruePredicate) should return NoPredicateID")
	}
	if pt.Find(PredLowerBound(x, 5)) != NoPredicateID {
		t.Fatalf("untracked predicate found")
	}

	// Track all four kinds at v=5; re-tracking returns identical IDs.
	idGE5 := pt.Track(PredLowerBound(x, 5), 0, 10)
	idLE5 := pt.Track(PredUpperBound(x, 5), 0, 10)
	idEQ5 := pt.Track(PredEqual(x, 5), 0, 10)
	idNE5 := pt.Track(PredNotEqual(x, 5), 0, 10)
	if pt.Track(PredLowerBound(x, 5), 0, 10) != idGE5 {
		t.Fatalf("duplicate Track allocated a new PredicateID")
	}
	if pt.NumTracked() != 4 || pt.PredicateOf(idEQ5) != PredEqual(x, 5) {
		t.Fatalf("NumTracked=%d, PredicateOf=%v", pt.NumTracked(), pt.PredicateOf(idEQ5))
	}

	// Level 1: advance lb 0 -> 5. Must trigger [x >= 5], NOT [x != 5] or [x == 5].
	tr.NewLevel()
	pt.OnLowerBound(x, 0, 5, 10)
	got := pt.DrainPending(nil)
	if len(got) != 1 || got[0] != idGE5 {
		t.Fatalf("after lb 0->5: got %v, want [%v]", got, idGE5)
	}

	// Level 2: advance lb 5 -> 6. minIdx was sitting at 5, so [x != 5] MUST fire now!
	tr.NewLevel()
	pt.OnLowerBound(x, 5, 6, 10)
	got = pt.DrainPending(nil)
	if len(got) != 1 || got[0] != idNE5 {
		t.Fatalf("after lb 5->6: got %v, want [%v]", got, idNE5)
	}

	// Backtrack to level 1 (lb=5, ub=10), then shrink ub 10 -> 5: must fire [x <= 5] and [x == 5].
	tr.BacktrackTo(1)
	pt.ClearPending()
	pt.OnUpperBound(x, 5, 10, 5)
	got = pt.DrainPending(nil)
	seen := make(map[PredicateID]bool, len(got))
	for _, id := range got {
		seen[id] = true
	}
	if !seen[idLE5] || !seen[idEQ5] || seen[idNE5] {
		t.Fatalf("after ub 10->5 (lb=5): got %v, want LE5 and EQ5 only", got)
	}

	// Backtrack to level 0 (lb=0, ub=10), then remove interior hole 5: must fire [x != 5].
	tr.BacktrackTo(0)
	pt.ClearPending()
	pt.OnHole(x, 5)
	got = pt.DrainPending(nil)
	if len(got) != 1 || got[0] != idNE5 {
		t.Fatalf("after OnHole(5): got %v, want [%v]", got, idNE5)
	}

	// Symmetric upper-bound edge case: shrink ub 10 -> 5 (maxIdx lands on 5),
	// then shrink ub 5 -> 4 -> maxIdx was sitting on oldUB=5, so [x != 5] MUST fire!
	tr.NewLevel()
	pt.OnUpperBound(x, 0, 10, 5)
	got = pt.DrainPending(nil)
	if len(got) != 1 || got[0] != idLE5 {
		t.Fatalf("after ub 10->5: got %v, want [%v]", got, idLE5)
	}
	tr.NewLevel()
	pt.OnUpperBound(x, 0, 5, 4)
	got = pt.DrainPending(nil)
	if len(got) != 1 || got[0] != idNE5 {
		t.Fatalf("after ub 5->4: got %v, want [%v]", got, idNE5)
	}

	// Sentinel boundary termination: passing math.MaxInt32 / math.MinInt32 must terminate cleanly.
	tr.BacktrackTo(0)
	pt.ClearPending()
	tr.NewLevel()
	pt.OnLowerBound(x, 0, math.MaxInt32, math.MaxInt32)
	pt.ClearPending()
	tr.BacktrackTo(0)
	tr.NewLevel()
	pt.OnUpperBound(x, math.MinInt32, 10, math.MinInt32)
	pt.ClearPending()
	tr.BacktrackTo(0)
}

// TestPredicateTrackerRandomizedProperty compares PredicateTracker notifications
// against a brute-force domain oracle over random Track calls, bound tightenings,
// hole removals, and backtracks.
func TestPredicateTrackerRandomizedProperty(t *testing.T) {
	rng := rand.New(rand.NewSource(2026))
	tr := NewTrail()
	pt := NewPredicateTracker(tr)

	const numVars = 6
	const minV, maxV int32 = -8, 8

	type domState struct {
		lb    int32
		ub    int32
		holes map[int32]bool
	}
	cloneStates := func(s []domState) []domState {
		out := make([]domState, len(s))
		for i := range s {
			h := make(map[int32]bool, len(s[i].holes))
			for k, v := range s[i].holes {
				h[k] = v
			}
			out[i] = domState{lb: s[i].lb, ub: s[i].ub, holes: h}
		}
		return out
	}
	isTrue := func(s []domState, p Predicate) bool {
		d := s[p.Domain()]
		v := p.Value()
		switch p.Kind() {
		case PredGE:
			return d.lb >= v
		case PredLE:
			return d.ub <= v
		case PredEQ:
			return d.lb == v && d.ub == v
		default:
			return v < d.lb || v > d.ub || d.holes[v]
		}
	}

	cur := make([]domState, numVars)
	for i := 0; i < numVars; i++ {
		pt.AddVariable()
		cur[i] = domState{lb: minV, ub: maxV, holes: make(map[int32]bool)}
	}

	var snapshots [][]domState
	var tracked []PredicateID
	var pendingBuf []PredicateID

	for step := 0; step < 6000; step++ {
		op := rng.Intn(100)
		switch {
		case op < 22: // Track a random predicate (possibly outside current bounds).
			x := DomainID(rng.Intn(numVars))
			kind := PredicateKind(rng.Intn(4))
			val := minV - 2 + int32(rng.Intn(int(maxV-minV)+5))
			p := NewPredicate(x, kind, val)
			id := pt.Track(p, cur[x].lb, cur[x].ub)
			if int(id) == len(tracked) {
				tracked = append(tracked, id)
			}

		case op < 45: // Raise lower bound (skipping interior holes as Assignments does).
			x := DomainID(rng.Intn(numVars))
			d := &cur[x]
			if d.lb >= d.ub {
				continue
			}
			beforeTrue := make([]bool, len(tracked))
			for i, id := range tracked {
				beforeTrue[i] = isTrue(cur, pt.PredicateOf(id))
			}

			oldLB := d.lb
			newLB := oldLB + 1 + int32(rng.Intn(int(d.ub-oldLB)))
			for newLB < d.ub && d.holes[newLB] {
				newLB++
			}
			d.lb = newLB
			pt.OnLowerBound(x, oldLB, newLB, d.ub)
			verifyNotifications(t, step, "OnLowerBound", pt, tracked, beforeTrue, cur, isTrue, &pendingBuf)

		case op < 68: // Lower upper bound (skipping interior holes).
			x := DomainID(rng.Intn(numVars))
			d := &cur[x]
			if d.lb >= d.ub {
				continue
			}
			beforeTrue := make([]bool, len(tracked))
			for i, id := range tracked {
				beforeTrue[i] = isTrue(cur, pt.PredicateOf(id))
			}

			oldUB := d.ub
			newUB := oldUB - 1 - int32(rng.Intn(int(oldUB-d.lb)))
			for newUB > d.lb && d.holes[newUB] {
				newUB--
			}
			d.ub = newUB
			pt.OnUpperBound(x, d.lb, oldUB, newUB)
			verifyNotifications(t, step, "OnUpperBound", pt, tracked, beforeTrue, cur, isTrue, &pendingBuf)

		case op < 80: // Remove a random interior hole.
			x := DomainID(rng.Intn(numVars))
			d := &cur[x]
			if d.ub-d.lb < 2 {
				continue
			}
			v := d.lb + 1 + int32(rng.Intn(int(d.ub-d.lb-1)))
			if d.holes[v] {
				continue
			}
			beforeTrue := make([]bool, len(tracked))
			for i, id := range tracked {
				beforeTrue[i] = isTrue(cur, pt.PredicateOf(id))
			}

			d.holes[v] = true
			pt.OnHole(x, v)
			verifyNotifications(t, step, "OnHole", pt, tracked, beforeTrue, cur, isTrue, &pendingBuf)

		case op < 90 && len(snapshots) < 10: // Open a new decision level.
			snapshots = append(snapshots, cloneStates(cur))
			tr.NewLevel()

		default: // Backtrack to a random earlier level.
			if len(snapshots) == 0 {
				continue
			}
			target := rng.Intn(len(snapshots))
			tr.BacktrackTo(target)
			pt.ClearPending()
			cur = snapshots[target]
			snapshots = snapshots[:target]
		}

		// Verify frontier invariants hold for every variable after every step.
		for x := DomainID(0); x < numVars; x++ {
			vt := &pt.vars[x]
			if len(vt.nodes) == 0 {
				continue
			}
			minIdx, maxIdx := unpackFrontier(tr.GetUint64(vt.frontier))
			if vt.nodes[minIdx].value > cur[x].lb {
				t.Fatalf("step %d var %d: frontier invariant broken minVal=%d > lb=%d",
					step, x, vt.nodes[minIdx].value, cur[x].lb)
			}
			if vt.nodes[maxIdx].value < cur[x].ub {
				t.Fatalf("step %d var %d: frontier invariant broken maxVal=%d < ub=%d",
					step, x, vt.nodes[maxIdx].value, cur[x].ub)
			}
		}
	}
}

func verifyNotifications[S any](
	t *testing.T,
	step int,
	op string,
	pt *PredicateTracker,
	tracked []PredicateID,
	beforeTrue []bool,
	state S,
	isTrue func(S, Predicate) bool,
	pendingBuf *[]PredicateID,
) {
	t.Helper()
	*pendingBuf = pt.DrainPending((*pendingBuf)[:0])
	emitted := make(map[PredicateID]bool, len(*pendingBuf))
	for _, id := range *pendingBuf {
		emitted[id] = true
		p := pt.PredicateOf(id)
		if !isTrue(state, p) {
			t.Fatalf("step %d %s: notified non-true predicate %v (id=%d)", step, op, p, id)
		}
	}
	for i, id := range tracked {
		p := pt.PredicateOf(id)
		after := isTrue(state, p)
		if !beforeTrue[i] && after && !emitted[id] {
			t.Fatalf("step %d %s: missed notification for newly true predicate %v (id=%d)", step, op, p, id)
		}
	}
}
