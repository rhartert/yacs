package engine

import (
	"math"
	"testing"
)

func TestPredMapZeroValue(t *testing.T) {
	var s predMap[struct{}]
	p := PredLowerBound(1, 5)
	if s.Contains(p) {
		t.Fatalf("zero predMap should not contain %v", p)
	}
	if _, ok := s.Get(p); ok {
		t.Fatalf("zero predMap Get should miss for %v", p)
	}
	s.Delete(p)
	s.Clear()

	if !s.Add(p) {
		t.Fatalf("Add on zero predMap should insert %v", p)
	}
	if s.Add(p) {
		t.Fatalf("duplicate Add should return false for %v", p)
	}
	if !s.Contains(p) {
		t.Fatalf("expected %v in predMap", p)
	}

	var m predMap[uint8]
	m.Put(p, 7)
	if got, ok := m.Get(p); !ok || got != 7 {
		t.Fatalf("Get(%v) = (%d, %v), want (7, true)", p, got, ok)
	}
}

func TestPredMapSetOpsAndGrowth(t *testing.T) {
	s := newPredMap[struct{}](0, 0)
	const n = 500
	preds := make([]Predicate, n)
	for i := range n {
		preds[i] = PredLowerBound(DomainID(i%17), int32(i-200))
		if !s.Add(preds[i]) {
			t.Fatalf("Add(%v) returned false unexpectedly", preds[i])
		}
	}
	for _, p := range preds {
		if !s.Contains(p) {
			t.Fatalf("missing %v after inserts/growth", p)
		}
	}

	// Delete every other entry to exercise backward-shift deletion across chains.
	for i := 0; i < n; i += 2 {
		s.Delete(preds[i])
	}
	for i, p := range preds {
		want := i%2 == 1
		if s.Contains(p) != want {
			t.Fatalf("Contains(%v) = %v, want %v", p, !want, want)
		}
	}

	// Re-inserting deleted keys must succeed without stale duplicates.
	for i := 0; i < n; i += 2 {
		if !s.Add(preds[i]) {
			t.Fatalf("re-Add(%v) returned false", preds[i])
		}
	}
	if s.len != n {
		t.Fatalf("len = %d, want %d", s.len, n)
	}

	s.Clear()
	if s.len != 0 {
		t.Fatalf("len after Clear = %d, want 0", s.len)
	}
	for _, p := range preds {
		if s.Contains(p) {
			t.Fatalf("stale %v visible after Clear", p)
		}
	}
}

func TestPredMapValuesDeleteAndShrink(t *testing.T) {
	m := newPredMap[uint8](64, 512)
	const n = 600
	for i := range n {
		p := PredUpperBound(DomainID(i%13), int32(i))
		m.Put(p, uint8(i%251))
	}
	if len(m.slots) <= 512 {
		t.Fatalf("expected backing slice > 512, got %d", len(m.slots))
	}

	// Overwrite and verify.
	target := PredUpperBound(DomainID(3%13), 3)
	m.Put(target, 99)
	if got, ok := m.Get(target); !ok || got != 99 {
		t.Fatalf("Get(%v) after overwrite = (%d, %v), want (99, true)", target, got, ok)
	}

	// Delete half the keys and verify remaining values stay intact after shifts.
	for i := 0; i < n; i += 2 {
		m.Delete(PredUpperBound(DomainID(i%13), int32(i)))
	}
	for i := 1; i < n; i += 2 {
		p := PredUpperBound(DomainID(i%13), int32(i))
		want := uint8(i % 251)
		if i == 3 {
			want = 99
		}
		if got, ok := m.Get(p); !ok || got != want {
			t.Fatalf("Get(%v) = (%d, %v), want (%d, true)", p, got, ok, want)
		}
	}

	// Clear must shrink backing slice when capacity exceeded maxCap.
	m.Clear()
	if len(m.slots) != predMapResetCap {
		t.Fatalf("len(slots) after shrink Clear = %d, want %d", len(m.slots), predMapResetCap)
	}
	if _, ok := m.Get(PredUpperBound(1, 1)); ok {
		t.Fatalf("stale entry visible after shrink Clear")
	}
}

func TestPredMapBackwardShiftCollisionCluster(t *testing.T) {
	// Force many keys into a small 64-slot table to guarantee colliding clusters
	// and cyclic wraparound near index 0.
	m := newPredMap[uint8](64, 0)
	mask := uint64(len(m.slots) - 1)
	var cluster []Predicate
	wantBucket := mask // force wraparound across end of slice
	for v := int32(0); len(cluster) < 12 && v < 100000; v++ {
		p := PredLowerBound(0, v)
		if hashPredicate(p)&mask == wantBucket {
			cluster = append(cluster, p)
			m.Put(p, uint8(len(cluster)))
		}
	}
	if len(cluster) < 6 {
		t.Fatalf("failed to construct colliding cluster: got %d keys", len(cluster))
	}

	// Delete the head repeatedly while verifying the remaining entries and values.
	for i := range len(cluster) {
		m.Delete(cluster[i])
		if _, ok := m.Get(cluster[i]); ok {
			t.Fatalf("deleted key %v still present", cluster[i])
		}
		for j := i + 1; j < len(cluster); j++ {
			want := uint8(j + 1)
			if got, ok := m.Get(cluster[j]); !ok || got != want {
				t.Fatalf("after deleting idx %d, Get(idx %d) = (%d, %v), want (%d, true)", i, j, got, ok, want)
			}
		}
	}
}

func TestPredMapGenerationWraparound(t *testing.T) {
	m := newPredMap[uint8](64, 0)
	p := PredNotEqual(2, 42)
	m.Put(p, 5)
	m.gen = math.MaxUint32
	p2 := PredNotEqual(3, 7)
	m.Put(p2, 9)

	// Next Clear wraps gen to 0 -> resets gen to 1 and zeroes slots so p is not resurrected.
	m.Clear()
	if m.gen != 1 {
		t.Fatalf("gen after wraparound = %d, want 1", m.gen)
	}
	if _, ok := m.Get(p); ok {
		t.Fatalf("stale entry %v resurrected after wraparound", p)
	}
	if _, ok := m.Get(p2); ok {
		t.Fatalf("stale entry %v visible after wraparound", p2)
	}
	if !m.Add(p) {
		t.Fatalf("expected Add(%v) to succeed after wraparound", p)
	}
}
