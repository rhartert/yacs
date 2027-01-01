package engine

const (
	minPredMapCap   = 64
	predMapResetCap = 4096
)

// hashPredicate computes a fast 64-bit avalanche hash over a packed Predicate
// so both high DomainID bits and low Value bits spread evenly across power-of-two tables.
func hashPredicate(p Predicate) uint64 {
	h := uint64(p)
	h ^= h >> 33
	h *= 0xff51afd7ed558ccd
	h ^= h >> 33
	return h
}

type predMapSlot[V any] struct {
	key Predicate
	gen uint32
	val V
}

// predMap is a flat, generation-stamped open-addressed hash table keyed by
// Predicate. Its zero value is ready to use; Clear runs in O(1) amortized time
// via generation bump and Delete uses tombstone-free backward-shift deletion.
//
// For struct{} and small value types (e.g. uint8), each slot is 16 bytes
// (4 slots per 64-byte cache line).
type predMap[V any] struct {
	slots  []predMapSlot[V]
	gen    uint32
	len    int
	maxCap int // if > 0, Clear shrinks slots back to predMapResetCap when exceeded
}

func newPredMap[V any](capacity, maxCap int) predMap[V] {
	capPow2 := nextPow2(max(capacity, minPredMapCap))
	return predMap[V]{
		slots:  make([]predMapSlot[V], capPow2),
		gen:    1,
		maxCap: maxCap,
	}
}

// Add inserts p with a zero value and returns true if p was not already present.
func (m *predMap[V]) Add(p Predicate) bool {
	if len(m.slots) == 0 {
		m.grow()
	}
	slots := m.slots
	mask := uint64(len(slots) - 1)
	idx := hashPredicate(p) & mask
	gen := m.gen
	for slots[idx].gen == gen {
		if slots[idx].key == p {
			return false
		}
		idx = (idx + 1) & mask
	}
	var zero V
	slots[idx] = predMapSlot[V]{key: p, gen: gen, val: zero}
	m.len++
	if m.len*2 > len(slots) {
		m.grow()
	}
	return true
}

// Contains reports whether p is currently present in the table.
func (m *predMap[V]) Contains(p Predicate) bool {
	if m.len == 0 {
		return false
	}
	slots := m.slots
	mask := uint64(len(slots) - 1)
	idx := hashPredicate(p) & mask
	gen := m.gen
	for slots[idx].gen == gen {
		if slots[idx].key == p {
			return true
		}
		idx = (idx + 1) & mask
	}
	return false
}

// Get returns the value stored for p and true if p is present.
func (m *predMap[V]) Get(p Predicate) (V, bool) {
	if m.len == 0 {
		var zero V
		return zero, false
	}
	slots := m.slots
	mask := uint64(len(slots) - 1)
	idx := hashPredicate(p) & mask
	gen := m.gen
	for slots[idx].gen == gen {
		if slots[idx].key == p {
			return slots[idx].val, true
		}
		idx = (idx + 1) & mask
	}
	var zero V
	return zero, false
}

// Put stores val for p, overwriting any existing value.
func (m *predMap[V]) Put(p Predicate, val V) {
	if len(m.slots) == 0 {
		m.grow()
	}
	slots := m.slots
	mask := uint64(len(slots) - 1)
	idx := hashPredicate(p) & mask
	gen := m.gen
	for slots[idx].gen == gen {
		if slots[idx].key == p {
			slots[idx].val = val
			return
		}
		idx = (idx + 1) & mask
	}
	slots[idx] = predMapSlot[V]{key: p, gen: gen, val: val}
	m.len++
	if m.len*2 > len(slots) {
		m.grow()
	}
}

// Delete removes p if present using backward-shift deletion so no tombstones
// accumulate in probe chains.
func (m *predMap[V]) Delete(p Predicate) {
	if m.len == 0 {
		return
	}
	slots := m.slots
	mask := uint64(len(slots) - 1)
	idx := hashPredicate(p) & mask
	gen := m.gen
	for slots[idx].gen == gen {
		if slots[idx].key == p {
			m.deleteAt(idx, mask, gen)
			return
		}
		idx = (idx + 1) & mask
	}
}

func (m *predMap[V]) deleteAt(hole, mask uint64, gen uint32) {
	slots := m.slots
	m.len--
	idx := (hole + 1) & mask
	for slots[idx].gen == gen {
		k := slots[idx].key
		want := hashPredicate(k) & mask
		// Shift idx back to hole iff hole lies cyclically in [want, idx).
		if (idx-want)&mask >= (idx-hole)&mask {
			slots[hole].key = k
			slots[hole].val = slots[idx].val
			hole = idx
		}
		idx = (idx + 1) & mask
	}
	slots[hole].gen = 0
}

// Clear removes all entries in O(1) amortized time via generation bump.
// If maxCap is positive and the backing slice grew past it, slots resets to
// predMapResetCap so rare large conflicts do not pin memory.
func (m *predMap[V]) Clear() {
	if m.len == 0 {
		return
	}
	m.len = 0
	if m.maxCap > 0 && len(m.slots) > m.maxCap {
		m.slots = make([]predMapSlot[V], predMapResetCap)
		m.gen = 1
		return
	}
	m.gen++
	if m.gen == 0 {
		m.gen = 1
		clear(m.slots)
	}
}

//go:noinline
func (m *predMap[V]) grow() {
	oldSlots := m.slots
	oldGen := m.gen
	newCap := max(len(oldSlots)*2, minPredMapCap)
	next := make([]predMapSlot[V], newCap)
	mask := uint64(newCap - 1)
	if oldGen != 0 {
		for _, slot := range oldSlots {
			if slot.gen != oldGen {
				continue
			}
			idx := hashPredicate(slot.key) & mask
			for next[idx].gen == 1 {
				idx = (idx + 1) & mask
			}
			next[idx] = predMapSlot[V]{key: slot.key, gen: 1, val: slot.val}
		}
	}
	m.slots = next
	m.gen = 1
}

func nextPow2(n int) int {
	p := 1
	for p < n {
		p <<= 1
	}
	return p
}
