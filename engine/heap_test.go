package engine

import (
	"math/rand"
	"testing"
)

func TestIntMaxHeapBasicAndTieBreaking(t *testing.T) {
	h := NewIntMaxHeap(4)
	if _, ok := h.Peek(); ok {
		t.Fatalf("Peek on empty heap succeeded")
	}
	if _, ok := h.Pop(); ok {
		t.Fatalf("Pop on empty heap succeeded")
	}

	// Equal scores break ties by smaller ID.
	h.PushOrUpdate(3, 1.0)
	h.PushOrUpdate(1, 1.0)
	h.PushOrUpdate(2, 1.0)
	h.PushOrUpdate(0, 1.0)

	for want := 0; want < 4; want++ {
		if peeked, ok := h.Peek(); !ok || peeked != want {
			t.Fatalf("Peek() = (%d, %v), want (%d, true)", peeked, ok, want)
		}
		got, ok := h.Pop()
		if !ok || got != want {
			t.Fatalf("Pop() = (%d, %v), want (%d, true)", got, ok, want)
		}
	}

	// Score updates (increase and decrease) plus auto-grow beyond initial capacity.
	h.PushOrUpdate(10, 5.0)
	h.PushOrUpdate(11, 2.0)
	h.PushOrUpdate(12, 8.0)
	h.PushOrUpdate(11, 10.0) // sift up to root
	h.PushOrUpdate(12, 1.0)  // sift down to bottom

	wantOrder := []int{11, 10, 12}
	for _, want := range wantOrder {
		got, ok := h.Pop()
		if !ok || got != want {
			t.Fatalf("Pop() = (%d, %v), want (%d, true)", got, ok, want)
		}
	}

	h.PushOrUpdate(0, 3.0)
	h.PushOrUpdate(1, 4.0)
	h.Clear()
	if h.Len() != 0 || h.Contains(0) || h.Contains(1) {
		t.Fatalf("Clear did not reset heap membership")
	}
}

func TestIntMaxHeapRandomizedAgainstOracle(t *testing.T) {
	rng := rand.New(rand.NewSource(99))
	const n = 40
	h := NewIntMaxHeap(8)
	h.Grow(n)

	inSet := make([]bool, n)
	scores := make([]float64, n)

	for step := 0; step < 4000; step++ {
		if rng.Intn(3) != 0 {
			id := rng.Intn(n)
			score := float64(rng.Intn(15))
			h.PushOrUpdate(id, score)
			inSet[id] = true
			scores[id] = score
		} else {
			bestID := -1
			for id := 0; id < n; id++ {
				if !inSet[id] {
					continue
				}
				if bestID == -1 || scores[id] > scores[bestID] || (scores[id] == scores[bestID] && id < bestID) {
					bestID = id
				}
			}
			got, ok := h.Pop()
			if bestID == -1 {
				if ok {
					t.Fatalf("step %d: Pop returned %d on empty oracle", step, got)
				}
			} else {
				if !ok || got != bestID {
					t.Fatalf("step %d: Pop = (%d, %v), want (%d, true)", step, got, ok, bestID)
				}
				inSet[bestID] = false
			}
		}

		// Verify Contains and Len match oracle.
		count := 0
		for id := 0; id < n; id++ {
			if h.Contains(id) != inSet[id] {
				t.Fatalf("step %d: Contains(%d) = %v, want %v", step, id, h.Contains(id), inSet[id])
			}
			if inSet[id] {
				count++
			}
		}
		if h.Len() != count {
			t.Fatalf("step %d: Len() = %d, want %d", step, h.Len(), count)
		}
	}
}

func TestPredicateHeap(t *testing.T) {
	h := NewPredicateHeap(4)
	if _, ok := h.Peek(); ok {
		t.Fatalf("Peek on empty PredicateHeap succeeded")
	}
	if _, ok := h.Pop(); ok {
		t.Fatalf("Pop on empty PredicateHeap succeeded")
	}

	rng := rand.New(rand.NewSource(7))
	for i := 0; i < 200; i++ {
		p := PredLowerBound(DomainID(i), int32(i))
		h.Push(p, uint64(rng.Intn(1000)))
	}
	if h.Len() != 200 {
		t.Fatalf("Len() = %d, want 200", h.Len())
	}

	prevKey := uint64(1 << 63)
	for h.Len() > 0 {
		peeked, ok := h.Peek()
		if !ok {
			t.Fatalf("Peek failed on non-empty heap")
		}
		popped, ok := h.Pop()
		if !ok || popped != peeked {
			t.Fatalf("Pop() = %+v, Peek() = %+v", popped, peeked)
		}
		if popped.Key > prevKey {
			t.Fatalf("heap order violated: %d > %d", popped.Key, prevKey)
		}
		prevKey = popped.Key
	}

	h.Push(PredEqual(0, 1), 42)
	h.Clear()
	if h.Len() != 0 {
		t.Fatalf("Clear did not empty PredicateHeap")
	}
}
