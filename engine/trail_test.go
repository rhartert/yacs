package engine

import (
	"math/rand"
	"testing"
)

func TestTrailDeduplicationAndBacktracking(t *testing.T) {
	tr := NewTrail()
	a := NewTrailedUint64(tr, 10)
	b := NewTrailedInt(tr, -5)

	// Level 0 modifications must not push entries onto the undo stack.
	a.Set(20)
	b.Set(-3)
	if len(tr.entries) != 0 {
		t.Fatalf("level-0 writes pushed %d entries, want 0", len(tr.entries))
	}

	// Level 1: multiple writes to the same slot save only once.
	tr.NewLevel()
	a.Set(30)
	a.Set(40)
	a.Set(50)
	if len(tr.entries) != 1 {
		t.Fatalf("expected 1 deduplicated entry at level 1, got %d", len(tr.entries))
	}

	// Level 2: modify both a and b.
	tr.NewLevel()
	a.Set(60)
	b.Inc() // -2
	b.Dec() // -3
	b.Add(10)
	if a.Value() != 60 || b.Value() != 7 {
		t.Fatalf("got a=%d b=%d, want 60, 7", a.Value(), b.Value())
	}

	// Backtrack to level 1: a returns to 50, b returns to -3.
	tr.BacktrackTo(1)
	if tr.Level() != 1 || a.Value() != 50 || b.Value() != -3 {
		t.Fatalf("after backtrack(1): level=%d a=%d b=%d", tr.Level(), a.Value(), b.Value())
	}

	// Regression check for prevSaved restoration:
	// - a was already saved at level 1, so modifying a again at level 1 must NOT push a duplicate.
	// - b was NOT saved at level 1 (only at level 2), so modifying b now at level 1 MUST save -3!
	entriesBefore := len(tr.entries)
	a.Set(55)
	if len(tr.entries) != entriesBefore {
		t.Fatalf("redundant save for a at level 1 after backtrack")
	}
	b.Set(99)
	if len(tr.entries) != entriesBefore+1 {
		t.Fatalf("missing save for b at level 1 after backtrack from level 2")
	}

	// Backtrack to level 0: a returns to 20, b returns to -3.
	tr.BacktrackTo(0)
	if tr.Level() != 0 || a.Value() != 20 || b.Value() != -3 || len(tr.entries) != 0 {
		t.Fatalf("after backtrack(0): level=%d a=%d b=%d entries=%d",
			tr.Level(), a.Value(), b.Value(), len(tr.entries))
	}

	// Out-of-range backtrack calls are safe no-ops.
	tr.BacktrackTo(5)
	tr.BacktrackTo(-1)
	if tr.Level() != 0 {
		t.Fatalf("level changed to %d after no-op backtracks", tr.Level())
	}
}

func TestTrailRandomizedAgainstSnapshots(t *testing.T) {
	rng := rand.New(rand.NewSource(42))
	tr := NewTrail()

	const numSlots = 16
	ids := make([]TrailedUint64ID, numSlots)
	cur := make([]uint64, numSlots)
	for i := range ids {
		initVal := rng.Uint64()
		ids[i] = tr.NewUint64(initVal)
		cur[i] = initVal
	}

	var snapshots [][]uint64

	for step := 0; step < 5000; step++ {
		op := rng.Intn(10)
		switch {
		case op < 5: // Mutate a random slot.
			slot := rng.Intn(numSlots)
			val := rng.Uint64()
			tr.SetUint64(ids[slot], val)
			cur[slot] = val
		case op < 8 && len(snapshots) < 12: // Open new level.
			snap := make([]uint64, numSlots)
			copy(snap, cur)
			snapshots = append(snapshots, snap)
			tr.NewLevel()
		default: // Backtrack to random earlier level.
			if len(snapshots) == 0 {
				continue
			}
			target := rng.Intn(len(snapshots))
			tr.BacktrackTo(target)
			copy(cur, snapshots[target])
			snapshots = snapshots[:target]
		}

		if tr.Level() != len(snapshots) {
			t.Fatalf("step %d: level=%d, want %d", step, tr.Level(), len(snapshots))
		}
		for i, id := range ids {
			if got := tr.GetUint64(id); got != cur[i] {
				t.Fatalf("step %d slot %d: got %d, want %d", step, i, got, cur[i])
			}
		}
	}
}
