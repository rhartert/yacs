package engine

const notInHeap = -1

// IntMaxHeap is a zero-dependency indexed binary max-heap over dense integer
// IDs keyed by float64 score (used for VSIDS variable ordering). Ties are
// broken deterministically in favor of the smaller ID.
type IntMaxHeap struct {
	heap   []int
	pos    []int
	scores []float64
}

// NewIntMaxHeap creates an IntMaxHeap pre-sized for IDs in [0, capacity).
func NewIntMaxHeap(capacity int) *IntMaxHeap {
	h := &IntMaxHeap{
		heap:   make([]int, 0, capacity),
		pos:    make([]int, capacity),
		scores: make([]float64, capacity),
	}
	for i := range h.pos {
		h.pos[i] = notInHeap
	}
	return h
}

// Grow ensures the heap can index element IDs in [0, n).
func (h *IntMaxHeap) Grow(n int) {
	if n <= len(h.pos) {
		return
	}
	oldLen := len(h.pos)
	if n <= cap(h.pos) {
		h.pos = h.pos[:n]
		h.scores = h.scores[:n]
	} else {
		newCap := max(n, cap(h.pos)*2)
		nextPos := make([]int, n, newCap)
		copy(nextPos, h.pos)
		h.pos = nextPos

		nextScores := make([]float64, n, newCap)
		copy(nextScores, h.scores)
		h.scores = nextScores
	}
	for i := oldLen; i < n; i++ {
		h.pos[i] = notInHeap
		h.scores[i] = 0
	}
}

// PushOrUpdate inserts id with score if absent, or updates its score and
// restores the heap property if already present.
func (h *IntMaxHeap) PushOrUpdate(id int, score float64) {
	if id >= len(h.pos) {
		h.Grow(id + 1)
	}
	old := h.scores[id]
	h.scores[id] = score
	idx := h.pos[id]
	if idx == notInHeap {
		idx = len(h.heap)
		h.heap = append(h.heap, id)
		h.pos[id] = idx
		h.siftUp(idx)
		return
	}
	if score > old {
		h.siftUp(idx)
	} else if score < old {
		h.siftDown(idx)
	}
}

// Peek returns the ID with the highest score without removing it.
func (h *IntMaxHeap) Peek() (int, bool) {
	if len(h.heap) == 0 {
		return 0, false
	}
	return h.heap[0], true
}

// Pop removes and returns the ID with the highest score.
func (h *IntMaxHeap) Pop() (int, bool) {
	if len(h.heap) == 0 {
		return 0, false
	}
	top := h.heap[0]
	h.pos[top] = notInHeap
	last := len(h.heap) - 1
	if last > 0 {
		moved := h.heap[last]
		h.heap[0] = moved
		h.pos[moved] = 0
		h.heap = h.heap[:last]
		h.siftDown(0)
	} else {
		h.heap = h.heap[:0]
	}
	return top, true
}

// Contains reports whether id is currently in the heap.
func (h *IntMaxHeap) Contains(id int) bool {
	return uint(id) < uint(len(h.pos)) && h.pos[id] != notInHeap
}

// Len returns the number of elements currently in the heap.
func (h *IntMaxHeap) Len() int {
	return len(h.heap)
}

// Clear removes all elements from the heap while preserving backing storage.
func (h *IntMaxHeap) Clear() {
	for _, id := range h.heap {
		h.pos[id] = notInHeap
	}
	h.heap = h.heap[:0]
}

func (h *IntMaxHeap) greater(a, b int) bool {
	sa, sb := h.scores[a], h.scores[b]
	if sa != sb {
		return sa > sb
	}
	return a < b
}

func (h *IntMaxHeap) siftUp(idx int) {
	id := h.heap[idx]
	for idx > 0 {
		parent := (idx - 1) >> 1
		pid := h.heap[parent]
		if !h.greater(id, pid) {
			break
		}
		h.heap[idx] = pid
		h.pos[pid] = idx
		idx = parent
	}
	h.heap[idx] = id
	h.pos[id] = idx
}

func (h *IntMaxHeap) siftDown(idx int) {
	n := len(h.heap)
	id := h.heap[idx]
	for {
		left := (idx << 1) + 1
		if left >= n {
			break
		}
		best := left
		if right := left + 1; right < n && h.greater(h.heap[right], h.heap[left]) {
			best = right
		}
		bestID := h.heap[best]
		if !h.greater(bestID, id) {
			break
		}
		h.heap[idx] = bestID
		h.pos[bestID] = idx
		idx = best
	}
	h.heap[idx] = id
	h.pos[id] = idx
}

// PredicateHeapEntry is a single entry in PredicateHeap.
type PredicateHeapEntry struct {
	Pred Predicate
	Key  uint64
}

// PredicateHeap is a reusable binary max-heap of (Predicate, Key) pairs
// ordered by descending Key (used by ResolutionResolver to resolve predicates
// in reverse chronological trail order).
type PredicateHeap struct {
	entries []PredicateHeapEntry
}

// NewPredicateHeap creates a PredicateHeap with the given initial capacity.
func NewPredicateHeap(capacity int) *PredicateHeap {
	return &PredicateHeap{
		entries: make([]PredicateHeapEntry, 0, capacity),
	}
}

// Push inserts (pred, key) into the heap.
func (h *PredicateHeap) Push(pred Predicate, key uint64) {
	h.entries = append(h.entries, PredicateHeapEntry{Pred: pred, Key: key})
	h.siftUp(len(h.entries) - 1)
}

// Pop removes and returns the entry with the largest Key.
func (h *PredicateHeap) Pop() (PredicateHeapEntry, bool) {
	if len(h.entries) == 0 {
		return PredicateHeapEntry{}, false
	}
	top := h.entries[0]
	last := len(h.entries) - 1
	if last > 0 {
		h.entries[0] = h.entries[last]
		h.entries = h.entries[:last]
		h.siftDown(0)
	} else {
		h.entries = h.entries[:0]
	}
	return top, true
}

// Peek returns the entry with the largest Key without removing it.
func (h *PredicateHeap) Peek() (PredicateHeapEntry, bool) {
	if len(h.entries) == 0 {
		return PredicateHeapEntry{}, false
	}
	return h.entries[0], true
}

// Clear empties the heap while retaining its backing array for reuse.
func (h *PredicateHeap) Clear() {
	h.entries = h.entries[:0]
}

// Len returns the number of entries currently in the heap.
func (h *PredicateHeap) Len() int {
	return len(h.entries)
}

func (h *PredicateHeap) siftUp(idx int) {
	entry := h.entries[idx]
	for idx > 0 {
		parent := (idx - 1) >> 1
		if entry.Key <= h.entries[parent].Key {
			break
		}
		h.entries[idx] = h.entries[parent]
		idx = parent
	}
	h.entries[idx] = entry
}

func (h *PredicateHeap) siftDown(idx int) {
	n := len(h.entries)
	entry := h.entries[idx]
	for {
		left := (idx << 1) + 1
		if left >= n {
			break
		}
		best := left
		if right := left + 1; right < n && h.entries[right].Key > h.entries[left].Key {
			best = right
		}
		if h.entries[best].Key <= entry.Key {
			break
		}
		h.entries[idx] = h.entries[best]
		idx = best
	}
	h.entries[idx] = entry
}
