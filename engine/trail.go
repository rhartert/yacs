package engine

// TrailedUint64ID identifies a reversible uint64 slot managed by a Trail.
// Storing the 4-byte ID directly avoids pointer indirection in flat arrays.
type TrailedUint64ID uint32

// Trail manages reversible uint64 slots with decision-level checkpoints.
// Each slot is saved at most once per decision level (deduplicated via
// lastSaved) and restored in reverse order on BacktrackTo. Level-0 writes are
// never recorded on the undo stack because slots initialize with lastSaved == 0.
type Trail struct {
	values      []uint64
	lastSaved   []int32
	entries     []trailSlotEntry
	levelStarts []int
	curLevel    int32
}

type trailSlotEntry struct {
	id        TrailedUint64ID
	prevSaved int32
	oldVal    uint64
}

// NewTrail creates an empty Trail at decision level 0.
func NewTrail() *Trail {
	return &Trail{}
}

// Level returns the current decision level.
func (t *Trail) Level() int {
	return int(t.curLevel)
}

// NewLevel opens a new decision-level checkpoint.
func (t *Trail) NewLevel() {
	t.levelStarts = append(t.levelStarts, len(t.entries))
	t.curLevel++
}

// BacktrackTo restores all trailed slots to their state at target decision level.
// Calls with level >= Level() are no-ops.
func (t *Trail) BacktrackTo(level int) {
	if level < 0 {
		level = 0
	}
	if level >= int(t.curLevel) {
		return
	}
	target := t.levelStarts[level]
	for i := len(t.entries) - 1; i >= target; i-- {
		e := t.entries[i]
		t.values[e.id] = e.oldVal
		t.lastSaved[e.id] = e.prevSaved
	}
	t.entries = t.entries[:target]
	t.levelStarts = t.levelStarts[:level]
	t.curLevel = int32(level)
}

// NewUint64 allocates a new reversible uint64 slot initialized to initVal.
func (t *Trail) NewUint64(initVal uint64) TrailedUint64ID {
	id := TrailedUint64ID(len(t.values))
	t.values = append(t.values, initVal)
	t.lastSaved = append(t.lastSaved, 0)
	return id
}

// GetUint64 returns the current value of slot id.
func (t *Trail) GetUint64(id TrailedUint64ID) uint64 {
	return t.values[id]
}

// SetUint64 updates slot id to val, saving its prior value on the undo stack
// if id has not yet been modified at the current decision level.
func (t *Trail) SetUint64(id TrailedUint64ID, val uint64) {
	old := t.values[id]
	if old == val {
		return
	}
	if t.lastSaved[id] != t.curLevel {
		t.entries = append(t.entries, trailSlotEntry{
			id:        id,
			prevSaved: t.lastSaved[id],
			oldVal:    old,
		})
		t.lastSaved[id] = t.curLevel
	}
	t.values[id] = val
}

// TrailedUint64 is a convenience handle over a Trail slot storing a uint64.
type TrailedUint64 struct {
	trail *Trail
	id    TrailedUint64ID
}

// NewTrailedUint64 allocates a TrailedUint64 backed by t.
func NewTrailedUint64(t *Trail, initVal uint64) TrailedUint64 {
	return TrailedUint64{trail: t, id: t.NewUint64(initVal)}
}

// ID returns the underlying slot identifier.
func (tu TrailedUint64) ID() TrailedUint64ID {
	return tu.id
}

// Value returns the current value of the trailed uint64.
func (tu TrailedUint64) Value() uint64 {
	return tu.trail.GetUint64(tu.id)
}

// Set updates the trailed uint64 value.
func (tu TrailedUint64) Set(val uint64) {
	tu.trail.SetUint64(tu.id, val)
}

// TrailedInt is a convenience handle over a Trail slot storing an int.
type TrailedInt struct {
	trail *Trail
	id    TrailedUint64ID
}

// NewTrailedInt allocates a TrailedInt backed by t.
func NewTrailedInt(t *Trail, initVal int) TrailedInt {
	return TrailedInt{trail: t, id: t.NewUint64(uint64(int64(initVal)))}
}

// Value returns the current value of the trailed int.
func (ti TrailedInt) Value() int {
	return int(int64(ti.trail.GetUint64(ti.id)))
}

// Set updates the trailed int value.
func (ti TrailedInt) Set(val int) {
	ti.trail.SetUint64(ti.id, uint64(int64(val)))
}

// Add adds delta to the trailed int and returns the updated value.
func (ti TrailedInt) Add(delta int) int {
	next := ti.Value() + delta
	ti.Set(next)
	return next
}

// Inc increments the trailed int by 1 and returns the updated value.
func (ti TrailedInt) Inc() int {
	return ti.Add(1)
}

// Dec decrements the trailed int by 1 and returns the updated value.
func (ti TrailedInt) Dec() int {
	return ti.Add(-1)
}
