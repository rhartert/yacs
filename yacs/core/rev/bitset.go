package rev

// SparseBitset implements the reversible sparse bitset data structure presented
// in [Demeulenaere et al].
//
// [Demeulenaere et al]: https://arxiv.org/abs/1604.06641
type SparseBitset struct {
	words    []R[uint64] // words
	index    []int       // index
	mask     []uint64    // mask
	nActiveR R[int]      // number of active words
}

// NewSparseBitset returns a new reversible BitSet.
func NewSparseBitset(trail *Trail, n int) *SparseBitset {
	nWords := (n + 63) / 64 // ceiling division
	sbs := &SparseBitset{
		words:    make([]R[uint64], nWords),
		index:    make([]int, nWords),
		mask:     make([]uint64, nWords),
		nActiveR: NewR(trail, nWords),
	}
	for i := 0; i < nWords; i++ {
		sbs.index[i] = i
		sbs.words[i] = NewR(trail, ^uint64(0))
	}

	if rest := n - (nWords-1)*64; rest != 0 {
		mask := uint64(1) << rest
		mask -= 1
		sbs.words[nWords-1].Set(sbs.words[nWords-1].Value() & mask)
	}

	return sbs
}

// IsEmpty returns whether the bitset is empty.
func (sbs *SparseBitset) IsEmpty() bool {
	return sbs.nActiveR.Value() == 0
}

func (sbs *SparseBitset) Word(w int) uint64 {
	return sbs.words[w].Value()
}

func (sbs *SparseBitset) ClearMask() {
	for i := sbs.nActiveR.Value() - 1; i >= 0; i-- {
		sbs.mask[sbs.index[i]] = 0
	}
}

func (sbs *SparseBitset) AddToMask(mask []uint64) {
	for i := sbs.nActiveR.Value() - 1; i >= 0; i-- {
		w := sbs.index[i]
		sbs.mask[w] |= mask[w]
	}
}

func (sbs *SparseBitset) ReverseMask() {
	for i := sbs.nActiveR.Value() - 1; i >= 0; i-- {
		w := sbs.index[i]
		sbs.mask[w] = ^sbs.mask[w]
	}
}

// FindIntersect returns the index of a word for which the intersection of the
// bit set and the mask is not zero. If the insection is non-zero for more than
// one word, the function returns one of them. It returns -1 if no such word
// exists.
func (sbs *SparseBitset) FindIntersect(mask []uint64) int {
	for i := sbs.nActiveR.Value() - 1; i >= 0; i-- {
		w := sbs.index[i]
		if sbs.mask[w]&mask[w] != 0 {
			return w
		}
	}
	return -1
}

func (sbs *SparseBitset) IntersectMask() {
	nActive := sbs.nActiveR.Value()
	for i := nActive - 1; i >= 0; i-- {
		w := sbs.index[i]
		word := sbs.words[w].Value()
		newWord := sbs.mask[w] & word
		if word != newWord {
			sbs.words[w].Set(newWord)
			if newWord == 0 {
				nActive--
				sbs.index[i] = sbs.index[nActive]
				sbs.index[nActive] = w
			}
		}
	}
	sbs.nActiveR.Set(nActive)
}
