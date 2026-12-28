package engine

// ResetSet is a dense integer set over [0, capacity) supporting O(1) Contains,
// Add, and Clear via generation stamping. Its zero value is ready to use; once
// any element slot exists (len(stamps) > 0), gen is strictly non-zero.
type ResetSet struct {
	stamps []uint16
	gen    uint16
}

// NewResetSet creates a ResetSet pre-sized for elements in [0, capacity).
func NewResetSet(capacity int) ResetSet {
	return ResetSet{
		stamps: make([]uint16, capacity),
		gen:    1,
	}
}

// Contains reports whether v is currently in the set.
func (rs *ResetSet) Contains(v int) bool {
	return uint(v) < uint(len(rs.stamps)) && rs.stamps[v] == rs.gen
}

// Add inserts v into the set, growing capacity automatically if needed.
func (rs *ResetSet) Add(v int) {
	if v < 0 {
		return
	}
	if v >= len(rs.stamps) {
		rs.grow(v + 1)
	}
	rs.stamps[v] = rs.gen
}

// Clear removes all elements from the set in O(1) amortized time.
func (rs *ResetSet) Clear() {
	rs.gen++
	if rs.gen == 0 {
		rs.gen = 1
		clear(rs.stamps)
	}
}

// Expand grows the set's capacity by one slot.
func (rs *ResetSet) Expand() {
	if rs.gen == 0 {
		rs.gen = 1
	}
	rs.stamps = append(rs.stamps, 0)
}

// EnsureCapacity guarantees the set can hold indices in [0, n) without further
// allocations.
func (rs *ResetSet) EnsureCapacity(n int) {
	if rs.gen == 0 {
		rs.gen = 1
	}
	if n > len(rs.stamps) {
		rs.grow(n)
	}
}

//go:noinline
func (rs *ResetSet) grow(n int) {
	if rs.gen == 0 {
		rs.gen = 1
	}
	if n <= cap(rs.stamps) {
		oldLen := len(rs.stamps)
		rs.stamps = rs.stamps[:n]
		clear(rs.stamps[oldLen:])
		return
	}
	newCap := max(n, cap(rs.stamps)*2)
	next := make([]uint16, n, newCap)
	copy(next, rs.stamps)
	rs.stamps = next
}

// EMA tracks an exponential moving average updated as
// value = decay*prev + (1-decay)*x for smoothing factor decay in [0, 1].
type EMA struct {
	decay float64
	value float64
	init  bool
}

// NewEMA creates an EMA with the given decay factor.
func NewEMA(decay float64) EMA {
	return EMA{decay: decay}
}

// Add incorporates a new sample x into the moving average.
func (e *EMA) Add(x float64) {
	if !e.init {
		e.init = true
		e.value = x
		return
	}
	e.value = e.decay*e.value + (1-e.decay)*x
}

// Val returns the current moving average value (0 before any samples are added).
func (e *EMA) Val() float64 {
	return e.value
}
