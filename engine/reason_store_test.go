package engine

import "testing"

func TestReasonStoreEagerPushAndBacktrack(t *testing.T) {
	rs := NewReasonStore()

	// Empty and all-TruePredicate pushes yield NoReason.
	if got := rs.Push(nil); got != NoReason {
		t.Fatalf("Push(nil) = %v, want NoReason", got)
	}
	if got := rs.Push([]Predicate{TruePredicate, TruePredicate}); got != NoReason {
		t.Fatalf("Push(all true) = %v, want NoReason", got)
	}
	if got := rs.PushSingle(TruePredicate); got != NoReason {
		t.Fatalf("PushSingle(true) = %v, want NoReason", got)
	}
	if got := rs.PushTwo(TruePredicate, TruePredicate); got != NoReason {
		t.Fatalf("PushTwo(true, true) = %v, want NoReason", got)
	}
	if rs.Slice(NoReason) != nil {
		t.Fatalf("Slice(NoReason) != nil")
	}

	// Level 0 reason persists across backtracks to level 0.
	p0 := PredLowerBound(0, 5)
	r0 := rs.PushSingle(p0)
	if r0 == NoReason || rs.IsNogood(r0) {
		t.Fatalf("unexpected r0: %v", r0)
	}
	if got := rs.Slice(r0); len(got) != 1 || got[0] != p0 {
		t.Fatalf("Slice(r0) = %v, want [%v]", got, p0)
	}

	// Level 1 filters TruePredicate and stores remaining predicates.
	rs.NewLevel()
	p1 := PredUpperBound(1, 3)
	p2 := PredNotEqual(2, 7)
	r1 := rs.Push([]Predicate{TruePredicate, p1, TruePredicate, p2})
	got1 := rs.Slice(r1)
	if len(got1) != 2 || got1[0] != p1 || got1[1] != p2 {
		t.Fatalf("Slice(r1) = %v, want [%v %v]", got1, p1, p2)
	}
	if cap(got1) != len(got1) {
		t.Fatalf("Slice(r1) cap=%d != len=%d; must be 3-index capped", cap(got1), len(got1))
	}

	// Level 2 push via PushTwo.
	rs.NewLevel()
	p3 := PredEqual(3, 9)
	r2 := rs.PushTwo(TruePredicate, p3)
	if got := rs.Slice(r2); len(got) != 1 || got[0] != p3 {
		t.Fatalf("Slice(r2) = %v, want [%v]", got, p3)
	}
	if rs.ArenaLen() != 4 {
		t.Fatalf("ArenaLen() = %d, want 4", rs.ArenaLen())
	}

	// Backtrack to level 1 truncates level 2 while preserving level 0 and level 1.
	rs.BacktrackTo(1)
	if rs.ArenaLen() != 3 {
		t.Fatalf("ArenaLen after BacktrackTo(1) = %d, want 3", rs.ArenaLen())
	}
	if got := rs.Slice(r1); len(got) != 2 || got[0] != p1 || got[1] != p2 {
		t.Fatalf("Slice(r1) corrupted after BacktrackTo(1): %v", got)
	}

	// Backtrack to level 0 truncates level 1 while keeping level 0.
	rs.BacktrackTo(0)
	if rs.ArenaLen() != 1 {
		t.Fatalf("ArenaLen after BacktrackTo(0) = %d, want 1", rs.ArenaLen())
	}
	if got := rs.Slice(r0); len(got) != 1 || got[0] != p0 {
		t.Fatalf("Slice(r0) corrupted after BacktrackTo(0): %v", got)
	}

	// Out-of-bounds backtrack calls are safe no-ops.
	rs.BacktrackTo(3)
	rs.BacktrackTo(-1)
	if rs.ArenaLen() != 1 {
		t.Fatalf("ArenaLen changed after no-op backtracks: %d", rs.ArenaLen())
	}
}

func TestReasonStoreNogoodEncoding(t *testing.T) {
	rs := NewReasonStore()
	cases := []struct {
		id  uint32
		idx uint32
	}{
		{0, 0},
		{1, 0},
		{42, 7},
		{0xFFFFFFFF, 0x7FFFFFFF},
	}

	for _, tc := range cases {
		ref := NogoodReason(tc.id, tc.idx)
		if ref == NoReason {
			t.Fatalf("NogoodReason(%d, %d) collided with NoReason", tc.id, tc.idx)
		}
		if !rs.IsNogood(ref) || !ref.IsNogood() {
			t.Fatalf("IsNogood(%v) = false", ref)
		}
		if rs.NogoodID(ref) != tc.id || ref.NogoodID() != tc.id {
			t.Fatalf("NogoodID = %d, want %d", rs.NogoodID(ref), tc.id)
		}
		if rs.PropagatedIdx(ref) != tc.idx || ref.PropagatedIdx() != tc.idx {
			t.Fatalf("PropagatedIdx = %d, want %d", rs.PropagatedIdx(ref), tc.idx)
		}
		if rs.Slice(ref) != nil {
			t.Fatalf("Slice on NogoodReason should return nil")
		}
	}
}
