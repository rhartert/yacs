package engine

// ReasonRef is a compact 8-byte tagged reference to the explanation of a
// propagated predicate.
//
// Encoding:
//   - NoReason (0): decision or root-level fact with no explanation.
//   - Bit 63 == 0 (non-zero): eager arena slice (offset in [0..31], length in [32..62]).
//   - Bit 63 == 1: zero-copy nogood reference (nogoodID in [0..31], propagatedIdx in [32..62]).
type ReasonRef uint64

// NoReason denotes the absence of an explanation (decisions and unconditional facts).
const NoReason ReasonRef = 0

// NogoodReason constructs a zero-copy ReasonRef pointing to a nogood propagation.
func NogoodReason(nogoodID, propagatedIdx uint32) ReasonRef {
	return ReasonRef(
		nogoodTagBit |
			uint64(nogoodID) |
			((uint64(propagatedIdx) & reasonMask31) << reasonUpperShift),
	)
}

// IsNogood reports whether r is a zero-copy nogood reference.
func (r ReasonRef) IsNogood() bool {
	return (uint64(r) & nogoodTagBit) != 0
}

// NogoodID extracts the nogood identifier from a nogood ReasonRef.
func (r ReasonRef) NogoodID() uint32 {
	return uint32(r)
}

// PropagatedIdx extracts the index of the propagated predicate within a nogood ReasonRef.
func (r ReasonRef) PropagatedIdx() uint32 {
	return uint32((uint64(r) >> reasonUpperShift) & reasonMask31)
}

// ReasonStore stores eager propagator explanation slices in a flat arena
// truncated in O(1) on BacktrackTo, while also decoding zero-copy NogoodReason
// references.
type ReasonStore struct {
	arena       []Predicate
	levelStarts []int
}

// NewReasonStore creates an empty ReasonStore at decision level 0.
func NewReasonStore() *ReasonStore {
	return &ReasonStore{
		arena: make([]Predicate, 0, 256),
	}
}

// NewLevel records an arena checkpoint for a new decision level.
func (rs *ReasonStore) NewLevel() {
	rs.levelStarts = append(rs.levelStarts, len(rs.arena))
}

// BacktrackTo truncates all eager explanations pushed above level in O(1).
func (rs *ReasonStore) BacktrackTo(level int) {
	if level < 0 {
		level = 0
	}
	if level >= len(rs.levelStarts) {
		return
	}
	rs.arena = rs.arena[:rs.levelStarts[level]]
	rs.levelStarts = rs.levelStarts[:level]
}

// Push appends preds to the flat arena, omitting any TruePredicate constants,
// and returns a ReasonRef for the stored slice (or NoReason if empty).
func (rs *ReasonStore) Push(preds []Predicate) ReasonRef {
	if len(preds) == 0 {
		return NoReason
	}
	offset := uint32(len(rs.arena))
	for _, p := range preds {
		if p.IsTrueConst() {
			continue
		}
		rs.arena = append(rs.arena, p)
	}
	length := uint32(len(rs.arena)) - offset
	if length == 0 {
		return NoReason
	}
	return eagerReasonRef(offset, length)
}

// PushSingle appends a single predicate reason without allocating a caller slice.
func (rs *ReasonStore) PushSingle(p Predicate) ReasonRef {
	if p.IsTrueConst() {
		return NoReason
	}
	offset := uint32(len(rs.arena))
	rs.arena = append(rs.arena, p)
	return eagerReasonRef(offset, 1)
}

// PushTwo appends a two-predicate reason without allocating a caller slice.
func (rs *ReasonStore) PushTwo(a, b Predicate) ReasonRef {
	offset := uint32(len(rs.arena))
	if !a.IsTrueConst() {
		rs.arena = append(rs.arena, a)
	}
	if !b.IsTrueConst() {
		rs.arena = append(rs.arena, b)
	}
	length := uint32(len(rs.arena)) - offset
	if length == 0 {
		return NoReason
	}
	return eagerReasonRef(offset, length)
}

// IsNogood reports whether ref encodes a zero-copy nogood reference.
func (rs *ReasonStore) IsNogood(ref ReasonRef) bool {
	return ref.IsNogood()
}

// NogoodID extracts the nogood ID from a nogood ReasonRef.
func (rs *ReasonStore) NogoodID(ref ReasonRef) uint32 {
	return ref.NogoodID()
}

// PropagatedIdx extracts the propagated predicate index from a nogood ReasonRef.
func (rs *ReasonStore) PropagatedIdx(ref ReasonRef) uint32 {
	return ref.PropagatedIdx()
}

// Slice returns the eager explanation predicates referenced by ref, or nil if
// ref is NoReason or a nogood reference. The returned slice is capped to its
// length to prevent callers from overwriting subsequent arena entries.
func (rs *ReasonStore) Slice(ref ReasonRef) []Predicate {
	if ref == NoReason || ref.IsNogood() {
		return nil
	}
	offset := uint32(ref)
	length := uint32((uint64(ref) >> reasonUpperShift) & reasonMask31)
	end := offset + length
	return rs.arena[offset:end:end]
}

// ArenaLen returns the number of predicates currently retained in the arena.
func (rs *ReasonStore) ArenaLen() int {
	return len(rs.arena)
}

const (
	nogoodTagBit     uint64 = 1 << 63
	reasonUpperShift        = 32 // bit offset of length (eager) or propagatedIdx (nogood)
	reasonMask31     uint64 = (1 << 31) - 1
)

func eagerReasonRef(offset, length uint32) ReasonRef {
	return ReasonRef(uint64(offset) | ((uint64(length) & reasonMask31) << reasonUpperShift))
}
