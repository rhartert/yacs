package engine

import "fmt"

// ResolutionResolver performs CP-native conflict analysis (1UIP and CPIP) with
// semantic per-variable collapsing, recursive nogood minimization, opportunistic
// LBD updates, and assumption UNSAT-core extraction.
//
// All scratch structures are owned by the resolver and reused across conflicts
// to avoid per-conflict heap allocations on the hot path.
type ResolutionResolver struct {
	currDL          *PredicateHeap
	seen            predMap[struct{}] // union of currDL, prevDL, and dl==0 predicates seen in this Analyze
	currVarCount    []int
	currVarsTouched []DomainID
	currVarDistinct int

	prevDL     []Predicate
	prevDLInfo []predMeta
	seenLevel  ResetSet
	maxPrevDL  int32

	bumpedVars ResetSet
	lbdSet     ResetSet

	tmpReason        []Predicate
	currList         []Predicate
	currCollapsed    []Predicate
	prevCollapsed    []Predicate
	prevCollapsedDL  []int32
	prevCollapsedPos []int32
	prevFinal        []Predicate
	prevFinalDL      []int32
	learnedBuf       []Predicate
	sxScratch        []Predicate
	exclScratch      []int32

	// Scratch for semantic collapsing and recursive minimization.
	varOrder       []DomainID
	byVar          []varBoundsSummary
	byVarMeta      []varBoundsMeta
	byVarSet       ResetSet
	nePredsBuf     []Predicate
	neMetaBuf      []predMeta
	nePool         []int32
	minState       predMap[uint8]
	minSkipIdx     int
	minSkipDom     DomainID
	minCurrDom     DomainID
	minSkipSummary varBoundsSummary
	minVisited     int
	minReasonBuf   []Predicate
	removedBuf     []bool
}

// NewResolutionResolver initializes a ResolutionResolver with reusable scratch buffers.
func NewResolutionResolver() *ResolutionResolver {
	return &ResolutionResolver{
		currDL:           NewPredicateHeap(32),
		seen:             newPredMap[struct{}](128, 0),
		currVarCount:     make([]int, 32),
		currVarsTouched:  make([]DomainID, 0, 16),
		prevDL:           make([]Predicate, 0, 32),
		prevDLInfo:       make([]predMeta, 0, 32),
		tmpReason:        make([]Predicate, 0, 32),
		currList:         make([]Predicate, 0, 16),
		currCollapsed:    make([]Predicate, 0, 16),
		prevCollapsed:    make([]Predicate, 0, 32),
		prevCollapsedDL:  make([]int32, 0, 32),
		prevCollapsedPos: make([]int32, 0, 32),
		prevFinal:        make([]Predicate, 0, 32),
		prevFinalDL:      make([]int32, 0, 32),
		learnedBuf:       make([]Predicate, 0, 32),
		sxScratch:        make([]Predicate, 0, 16),
		exclScratch:      make([]int32, 0, 16),
		varOrder:         make([]DomainID, 0, 16),
		byVar:            make([]varBoundsSummary, 32),
		byVarMeta:        make([]varBoundsMeta, 32),
		nePredsBuf:       make([]Predicate, 0, 16),
		neMetaBuf:        make([]predMeta, 0, 16),
		nePool:           make([]int32, 0, 16),
		minState:         newPredMap[uint8](128, 16384),
		minReasonBuf:     make([]Predicate, 0, 64),
		removedBuf:       make([]bool, 0, 32),
	}
}

// Analyze resolves conflict against a's propagation trail into a learned nogood,
// returning (learned, backtrackLevel, lbd). The returned slice is backed by a
// resolver-owned buffer valid until the next Analyze call.
//
// Current-decision-level predicates are placed first in learned so position 0
// holds the asserting (1UIP) or CPIP target predicate. When useCPIP is true,
// resolution stops early once all current-level predicates target a single
// variable and Extended Nogood Propagation is guaranteed to propagate at
// backtrackLevel.
func (r *ResolutionResolver) Analyze(
	a *Assignments,
	nogoods *NogoodPropagator,
	conflict []Predicate,
	useCPIP bool,
	onBumpVar func(DomainID),
) (learned []Predicate, backtrackLevel int, lbd uint32) {
	r.resetScratch()

	curDL := int32(a.DecisionLevel())
	for _, p := range conflict {
		r.insertPred(a, p, curDL, onBumpVar)
	}

	// If every conflict predicate originated below curDL, promote the highest
	// level in prevDL so resolution proceeds at the actual conflict level.
	if r.currDL.Len() == 0 {
		if r.maxPrevDL == 0 {
			return nil, 0, 0
		}
		curDL = r.promoteMaxPrevDL(a)
	}

	// Main resolution loop: resolve in reverse chronological trail order until
	// 1UIP, a decision entry, or a propagating CPIP cut is reached.
	decisionPred := NoPredicate
	for r.currDL.Len() > 1 {
		top, _ := r.currDL.Peek()
		topPos := int(top.Key >> 1)
		entry := a.TrailEntryAt(topPos)
		if entry.IsDecision {
			decisionPred = entry.Pred
			break
		}
		if useCPIP && r.currVarDistinct == 1 && r.canStopCPIP(a, top.Pred.Domain()) {
			break
		}

		r.currDL.Pop()
		r.seen.Delete(top.Pred)
		r.decCurrVar(top.Pred.Domain())

		r.expandReason(a, nogoods, entry.Reason, curDL, onBumpVar)
	}

	// Semantically minimize current-level predicates. When resolution stopped at
	// a decision (e.g., an interior PredEQ decision lifted to a wide interval),
	// fall back to decisionPred whenever 1UIP mode requires a single asserting
	// literal or CPIP cannot guarantee propagation at maxPrevDL.
	currCollapsed := r.collapseCurrDL(a)
	if decisionPred != NoPredicate && len(currCollapsed) > 1 {
		fallBack := !useCPIP
		if useCPIP {
			x := currCollapsed[0].Domain()
			r.sxScratch = r.collectPredsForVar(x, currCollapsed, r.prevDL, r.sxScratch[:0])
			fallBack = !r.willPropagateAt(a, x, r.sxScratch, r.maxPrevDL)
		}
		if fallBack {
			r.currCollapsed = append(r.currCollapsed[:0], decisionPred)
			currCollapsed = r.currCollapsed
		}
	}

	prevCollapsed := r.collapsePrevDL(a)

	// Recursively eliminate previous-level predicates implied by surviving ones.
	prevFinal, prevFinalDL := r.minimizePrevDL(a, nogoods)

	btLevel := int(maxInt32(prevFinalDL))

	// CPIP safety guard: if recursive minimization lowered btLevel such that a
	// multi-predicate CPIP cut would no longer propagate, retain prevCollapsed
	// (and fall back to decisionPred if still non-propagating).
	if useCPIP && len(currCollapsed) > 1 {
		x := currCollapsed[0].Domain()
		r.sxScratch = r.collectPredsForVar(x, currCollapsed, prevFinal, r.sxScratch[:0])
		if !r.willPropagateAt(a, x, r.sxScratch, int32(btLevel)) {
			prevFinal = prevCollapsed
			prevFinalDL = r.prevCollapsedDL
			btLevel = int(maxInt32(prevFinalDL))
			if decisionPred != NoPredicate {
				r.sxScratch = r.collectPredsForVar(x, currCollapsed, prevFinal, r.sxScratch[:0])
				if !r.willPropagateAt(a, x, r.sxScratch, int32(btLevel)) {
					r.currCollapsed = append(r.currCollapsed[:0], decisionPred)
					currCollapsed = r.currCollapsed
				}
			}
		}
	}

	// Assemble learned nogood with current-level predicates first.
	r.learnedBuf = append(r.learnedBuf[:0], currCollapsed...)
	r.learnedBuf = append(r.learnedBuf, prevFinal...)

	lbd = r.computeLearnedLBD(curDL, currCollapsed, prevFinalDL)
	return r.learnedBuf, btLevel, lbd
}

// AnalyzeAssumptionsConflict resolves conflict (at decision level <= the number
// of active assumptions) backward along a's trail down to a subset of
// assumptionSet that forms a sound UNSAT core.
func (r *ResolutionResolver) AnalyzeAssumptionsConflict(
	a *Assignments,
	nogoods *NogoodPropagator,
	conflict []Predicate,
	assumptionSet map[Predicate]bool,
) []Predicate {
	r.seen.Clear()
	r.currDL.Clear()

	for _, p := range conflict {
		r.pushAssumptionPred(a, p)
	}

	core := make([]Predicate, 0, 8)
	inCore := make(map[Predicate]struct{}, 8)

	for r.currDL.Len() > 0 {
		top, _ := r.currDL.Pop()
		topPos := int(top.Key >> 1)
		entry := a.TrailEntryAt(topPos)
		if entry.IsDecision {
			if matched, ok := matchAssumption(top.Pred, entry.Pred, assumptionSet); ok {
				if _, seen := inCore[matched]; !seen {
					inCore[matched] = struct{}{}
					core = append(core, matched)
				}
			}
			continue
		}
		if entry.Reason == NoReason {
			continue
		}
		var reason []Predicate
		if entry.Reason.IsNogood() {
			r.tmpReason = nogoods.ResolveReason(entry.Reason, r.tmpReason[:0])
			reason = r.tmpReason
		} else {
			reason = a.Reasons().Slice(entry.Reason)
		}
		for _, rp := range reason {
			r.pushAssumptionPred(a, rp)
		}
	}

	r.seen.Clear()
	return core
}

const (
	minStateKeep       uint8 = 1
	minStateRedundant  uint8 = 2
	minStateVisiting   uint8 = 3
	maxMinimizeVisited int   = 512
)

type predMeta struct {
	dl  int32
	pos int32
}

type varBoundsMeta struct {
	lb predMeta
	ub predMeta
}

type varBoundsSummary struct {
	hasLB   bool
	hasUB   bool
	neCount uint16
	maxLB   int32
	minUB   int32
}

func (s *varBoundsSummary) add(p Predicate) {
	v := p.Value()
	k := p.Kind()
	if k == PredNE {
		if s.neCount < ^uint16(0) {
			s.neCount++
		}
		return
	}
	if k != PredLE && (!s.hasLB || v > s.maxLB) {
		s.hasLB = true
		s.maxLB = v
	}
	if k != PredGE && (!s.hasUB || v < s.minUB) {
		s.hasUB = true
		s.minUB = v
	}
}

func (r *ResolutionResolver) resetScratch() {
	r.seen.Clear()
	r.currDL.Clear()
	for _, dom := range r.currVarsTouched {
		r.currVarCount[dom] = 0
	}
	r.currVarsTouched = r.currVarsTouched[:0]
	r.currVarDistinct = 0

	r.prevDL = r.prevDL[:0]
	r.prevDLInfo = r.prevDLInfo[:0]
	r.seenLevel.Clear()
	r.maxPrevDL = 0
	r.bumpedVars.Clear()
	r.minState.Clear()
}

func (r *ResolutionResolver) incCurrVar(dom DomainID) {
	if int(dom) >= len(r.currVarCount) {
		r.growCurrVarCount(int(dom) + 1)
	}
	c := r.currVarCount[dom]
	if c == 0 {
		r.currVarDistinct++
		r.currVarsTouched = append(r.currVarsTouched, dom)
	}
	r.currVarCount[dom] = c + 1
}

func (r *ResolutionResolver) decCurrVar(dom DomainID) {
	r.currVarCount[dom]--
	if r.currVarCount[dom] == 0 {
		r.currVarDistinct--
	}
}

//go:noinline
func (r *ResolutionResolver) growCurrVarCount(n int) {
	next := make([]int, max(n, len(r.currVarCount)*2))
	copy(next, r.currVarCount)
	r.currVarCount = next
}

func (r *ResolutionResolver) ensureByVar(dom DomainID) {
	if int(dom) >= len(r.byVar) {
		r.growByVar(int(dom) + 1)
	}
}

//go:noinline
func (r *ResolutionResolver) growByVar(n int) {
	newCap := max(n, len(r.byVar)*2)
	next := make([]varBoundsSummary, newCap)
	copy(next, r.byVar)
	r.byVar = next
	nextMeta := make([]varBoundsMeta, newCap)
	copy(nextMeta, r.byVarMeta)
	r.byVarMeta = nextMeta
}

// insertPred decomposes PredEQ and routes p to currDL or prevDL based on UpdateInfo.
func (r *ResolutionResolver) insertPred(
	a *Assignments,
	p Predicate,
	curDL int32,
	onBumpVar func(DomainID),
) {
	if p == NoPredicate || p.IsTrueConst() {
		return
	}
	if p.Kind() == PredEQ {
		r.insertPred(a, PredLowerBound(p.Domain(), p.Value()), curDL, onBumpVar)
		r.insertPred(a, PredUpperBound(p.Domain(), p.Value()), curDL, onBumpVar)
		return
	}
	// Deduplicate across currDL, prevDL, and dl==0 predicates in one probe
	// before paying for UpdateInfo.
	if !r.seen.Add(p) {
		return
	}

	dl, pos, ok := a.UpdateInfo(p)
	if !ok {
		panic(fmt.Sprintf("engine: conflict analysis encountered non-true predicate %s", p))
	}
	if dl == 0 {
		return
	}

	dom := p.Domain()
	if onBumpVar != nil && !r.bumpedVars.Contains(int(dom)) {
		r.bumpedVars.Add(int(dom))
		onBumpVar(dom)
	}

	if dl < curDL {
		r.prevDL = append(r.prevDL, p)
		r.prevDLInfo = append(r.prevDLInfo, predMeta{dl: dl, pos: pos})
		r.seenLevel.Add(int(dl))
		if dl > r.maxPrevDL {
			r.maxPrevDL = dl
		}
		return
	}

	r.incCurrVar(dom)
	r.currDL.Push(p, trailHeapKey(a, p, pos))
}

func (r *ResolutionResolver) promoteMaxPrevDL(a *Assignments) int32 {
	targetDL := r.maxPrevDL
	r.maxPrevDL = 0
	r.seenLevel.Clear()
	kept := r.prevDL[:0]
	keptInfo := r.prevDLInfo[:0]
	for i, p := range r.prevDL {
		meta := r.prevDLInfo[i]
		if meta.dl == targetDL {
			r.incCurrVar(p.Domain())
			r.currDL.Push(p, trailHeapKey(a, p, meta.pos))
			continue
		}
		kept = append(kept, p)
		keptInfo = append(keptInfo, meta)
		r.seenLevel.Add(int(meta.dl))
		if meta.dl > r.maxPrevDL {
			r.maxPrevDL = meta.dl
		}
	}
	r.prevDL = kept
	r.prevDLInfo = keptInfo
	return targetDL
}

func (r *ResolutionResolver) expandReason(
	a *Assignments,
	nogoods *NogoodPropagator,
	ref ReasonRef,
	curDL int32,
	onBumpVar func(DomainID),
) {
	if ref == NoReason {
		return
	}
	var reason []Predicate
	if ref.IsNogood() {
		ngID := ref.NogoodID()
		r.tmpReason = nogoods.ResolveReason(ref, r.tmpReason[:0])
		reason = r.tmpReason
		if ng := &nogoods.nogoods[ngID]; ng.learned {
			nogoods.bumpNogood(ng)
			if ng.lbd > 2 {
				if newLBD := r.computeNogoodLBD(a, nogoods.predsOf(ng)); newLBD < ng.lbd {
					nogoods.updateLBD(ngID, newLBD)
				}
			}
		}
	} else {
		reason = a.Reasons().Slice(ref)
	}
	for _, rp := range reason {
		r.insertPred(a, rp, curDL, onBumpVar)
	}
}

// canStopCPIP reports whether stopping now (with all currDL predicates on x)
// yields a nogood guaranteed to propagate at tentative backtrack level maxPrevDL.
func (r *ResolutionResolver) canStopCPIP(a *Assignments, x DomainID) bool {
	r.sxScratch = r.sxScratch[:0]
	for _, e := range r.currDL.entries {
		r.sxScratch = append(r.sxScratch, e.Pred)
	}
	for _, p := range r.prevDL {
		if p.Domain() == x {
			r.sxScratch = append(r.sxScratch, p)
		}
	}
	return r.willPropagateAt(a, x, r.sxScratch, r.maxPrevDL)
}

// willPropagateAt checks whether the single-variable predicate set sx on x is
// guaranteed to propagate at btLevel under Extended Nogood Propagation, ensuring
// CPIP search progress/termination. Propagation is guaranteed if any of three
// conditions holds:
//  1. sx collapses to at most one atomic predicate (standard asserting unit).
//  2. The forbidden interval width is <= smallInteriorRangeLimit (holes punched).
//  3. Either lb(x) or ub(x) at btLevel lies in [minForb, maxForb] \ excl (bound tightened).
func (r *ResolutionResolver) willPropagateAt(
	a *Assignments,
	x DomainID,
	sx []Predicate,
	btLevel int32,
) bool {
	fs, excl := summarizeForbiddenSet(a, x, sx, r.exclScratch)
	r.exclScratch = excl

	collapsedCount := len(excl)
	if fs.hasLB {
		collapsedCount++
	}
	if fs.hasUB {
		collapsedCount++
	}
	if collapsedCount <= 1 {
		return true
	}
	if int64(fs.maxForb)-int64(fs.minForb) <= smallInteriorRangeLimit {
		return true
	}

	lbAtBT := a.LowerBoundAtLevel(x, btLevel)
	if fs.minForb <= lbAtBT && lbAtBT <= fs.maxForb && !containsInt32(excl, lbAtBT) {
		return true
	}
	ubAtBT := a.UpperBoundAtLevel(x, btLevel)
	if fs.minForb <= ubAtBT && ubAtBT <= fs.maxForb && !containsInt32(excl, ubAtBT) {
		return true
	}
	return false
}

// collapseCurrDL semantically minimizes the remaining current-level predicates,
// recombining [x >= v] ∧ [x <= v] into a single [x == v] asserting predicate.
func (r *ResolutionResolver) collapseCurrDL(a *Assignments) []Predicate {
	n := r.currDL.Len()
	if n == 0 {
		r.currCollapsed = r.currCollapsed[:0]
		return r.currCollapsed
	}
	if n == 1 {
		entry, _ := r.currDL.Pop()
		r.currCollapsed = append(r.currCollapsed[:0], entry.Pred)
		return r.currCollapsed
	}
	r.currList = r.currList[:0]
	for r.currDL.Len() > 0 {
		entry, _ := r.currDL.Pop()
		r.currList = append(r.currList, entry.Pred)
	}
	r.currCollapsed = r.collapseSlice(a, r.currList, r.currCollapsed[:0], true)
	return r.currCollapsed
}

// collapsePrevDL semantically minimizes prevDL per variable and drops any
// previous-level predicate already entailed by currCollapsed. It leaves
// [x >= v] and [x <= v] separate so minimizePrevDL can independently drop
// whichever bound is implied by surviving predicates, while preserving each
// surviving predicate's (dl, pos) from insertPred.
func (r *ResolutionResolver) collapsePrevDL(a *Assignments) []Predicate {
	dst := r.prevCollapsed[:0]
	dstDL := r.prevCollapsedDL[:0]
	dstPos := r.prevCollapsedPos[:0]

	if len(r.prevDL) <= 1 {
		for i, p := range r.prevDL {
			dst = append(dst, p)
			dstDL = append(dstDL, r.prevDLInfo[i].dl)
			dstPos = append(dstPos, r.prevDLInfo[i].pos)
		}
		r.prevCollapsed = dst
		r.prevCollapsedDL = dstDL
		r.prevCollapsedPos = dstPos
	} else {
		r.varOrder = r.varOrder[:0]
		r.byVarSet.Clear()
		r.nePredsBuf = r.nePredsBuf[:0]
		r.neMetaBuf = r.neMetaBuf[:0]
		r.nePool = r.nePool[:0]

		for i, p := range r.prevDL {
			meta := r.prevDLInfo[i]
			dom := p.Domain()
			r.ensureByVar(dom)
			if !r.byVarSet.Contains(int(dom)) {
				r.byVarSet.Add(int(dom))
				r.byVar[dom] = varBoundsSummary{}
				r.varOrder = append(r.varOrder, dom)
			}
			s := &r.byVar[dom]
			v := p.Value()
			switch p.Kind() {
			case PredGE:
				if !s.hasLB || v > s.maxLB {
					s.hasLB = true
					s.maxLB = v
					r.byVarMeta[dom].lb = meta
				}
			case PredLE:
				if !s.hasUB || v < s.minUB {
					s.hasUB = true
					s.minUB = v
					r.byVarMeta[dom].ub = meta
				}
			case PredNE:
				if s.neCount < ^uint16(0) {
					s.neCount++
				}
				r.nePredsBuf = append(r.nePredsBuf, p)
				r.neMetaBuf = append(r.neMetaBuf, meta)
			}
		}

		for _, dom := range r.varOrder {
			s := r.byVar[dom]
			bm := r.byVarMeta[dom]
			lo := a.InitLowerBound(dom)
			if s.hasLB {
				dst = append(dst, PredLowerBound(dom, s.maxLB))
				dstDL = append(dstDL, bm.lb.dl)
				dstPos = append(dstPos, bm.lb.pos)
				if s.maxLB > lo {
					lo = s.maxLB
				}
			}
			hi := a.InitUpperBound(dom)
			if s.hasUB {
				dst = append(dst, PredUpperBound(dom, s.minUB))
				dstDL = append(dstDL, bm.ub.dl)
				dstPos = append(dstPos, bm.ub.pos)
				if s.minUB < hi {
					hi = s.minUB
				}
			}
			if s.neCount == 0 {
				continue
			}

			neStart := len(r.nePool)
			for i, p := range r.nePredsBuf {
				if p.Domain() != dom {
					continue
				}
				v := p.Value()
				if v < lo || v > hi || containsInt32(r.nePool[neStart:], v) {
					continue
				}
				r.nePool = append(r.nePool, v)
				meta := r.neMetaBuf[i]
				dst = append(dst, p)
				dstDL = append(dstDL, meta.dl)
				dstPos = append(dstPos, meta.pos)
			}
		}
		r.prevCollapsed = dst
		r.prevCollapsedDL = dstDL
		r.prevCollapsedPos = dstPos
	}

	if len(r.currCollapsed) == 0 || len(r.prevCollapsed) == 0 {
		return r.prevCollapsed
	}

	currDom := r.currCollapsed[0].Domain()
	kept := r.prevCollapsed[:0]
	keptDL := r.prevCollapsedDL[:0]
	keptPos := r.prevCollapsedPos[:0]
	for i, p := range r.prevCollapsed {
		if p.Domain() == currDom && entailedByVarPreds(p, r.currCollapsed) {
			continue
		}
		kept = append(kept, p)
		keptDL = append(keptDL, r.prevCollapsedDL[i])
		keptPos = append(keptPos, r.prevCollapsedPos[i])
	}
	r.prevCollapsed = kept
	r.prevCollapsedDL = keptDL
	r.prevCollapsedPos = keptPos
	return r.prevCollapsed
}

// collapseSlice performs per-variable semantic minimization: keeps the tightest
// maxLB and minUB per domain, drops [x != d] outside [maxLB, minUB], and
// deduplicates [x != d]. When combineEQ is true, tight bounds with maxLB == minUB
// are recombined into a single PredEQ predicate.
func (r *ResolutionResolver) collapseSlice(a *Assignments, src []Predicate, dst []Predicate, combineEQ bool) []Predicate {
	if len(src) <= 1 {
		return append(dst, src...)
	}

	r.varOrder = r.varOrder[:0]
	r.byVarSet.Clear()
	r.nePredsBuf = r.nePredsBuf[:0]
	r.nePool = r.nePool[:0]

	// Pass 1: record tightest LB/UB, unique variable order, and PredNE subset.
	for _, p := range src {
		dom := p.Domain()
		r.ensureByVar(dom)
		if !r.byVarSet.Contains(int(dom)) {
			r.byVarSet.Add(int(dom))
			r.byVar[dom] = varBoundsSummary{}
			r.varOrder = append(r.varOrder, dom)
		}
		r.byVar[dom].add(p)
		if p.Kind() == PredNE {
			r.nePredsBuf = append(r.nePredsBuf, p)
		}
	}

	// Pass 2: emit tightest bounds and filtered unique NE predicates per variable.
	for _, dom := range r.varOrder {
		s := r.byVar[dom]
		if combineEQ && s.hasLB && s.hasUB && s.maxLB == s.minUB {
			dst = append(dst, PredEqual(dom, s.maxLB))
			continue
		}
		lo := a.InitLowerBound(dom)
		if s.hasLB {
			dst = append(dst, PredLowerBound(dom, s.maxLB))
			if s.maxLB > lo {
				lo = s.maxLB
			}
		}
		hi := a.InitUpperBound(dom)
		if s.hasUB {
			dst = append(dst, PredUpperBound(dom, s.minUB))
			if s.minUB < hi {
				hi = s.minUB
			}
		}
		if s.neCount == 0 {
			continue
		}

		neStart := len(r.nePool)
		for _, p := range r.nePredsBuf {
			if p.Domain() != dom {
				continue
			}
			v := p.Value()
			if v < lo || v > hi || containsInt32(r.nePool[neStart:], v) {
				continue
			}
			r.nePool = append(r.nePool, v)
			dst = append(dst, p)
		}
	}
	return dst
}

// minimizePrevDL runs memoized recursive minimization over r.prevCollapsed,
// dropping any non-decision predicate whose explanation chain is fully entailed
// by root facts and the remaining surviving predicates.
func (r *ResolutionResolver) minimizePrevDL(a *Assignments, nogoods *NogoodPropagator) ([]Predicate, []int32) {
	n := len(r.prevCollapsed)
	if n == 0 {
		r.prevFinal = r.prevFinal[:0]
		r.prevFinalDL = r.prevFinalDL[:0]
		return r.prevCollapsed, r.prevFinalDL
	}

	if cap(r.removedBuf) < n {
		r.removedBuf = make([]bool, n)
	} else {
		r.removedBuf = r.removedBuf[:n]
		clear(r.removedBuf)
	}

	r.buildMinSummary()

	for i, q := range r.prevCollapsed {
		pos := r.prevCollapsedPos[i]
		entry := a.TrailEntryAt(int(pos))
		if entry.IsDecision {
			continue
		}
		dom := q.Domain()
		if entry.Reason == NoReason {
			r.removedBuf[i] = true
			r.byVar[dom] = r.summaryWithout(i, q, dom)
			continue
		}

		// Clear per-candidate DFS states so predicates cached via a later
		// survivor cannot cause that survivor to self-justify later.
		r.minState.Clear()
		r.minSkipIdx = i
		r.minSkipDom = dom
		r.minSkipSummary = r.summaryWithout(i, q, dom)
		r.minVisited = 0
		if r.reasonEntailed(a, nogoods, entry.Reason) {
			r.removedBuf[i] = true
			r.byVar[dom] = r.minSkipSummary
		}
	}

	r.prevFinal = r.prevFinal[:0]
	r.prevFinalDL = r.prevFinalDL[:0]
	for i, q := range r.prevCollapsed {
		if !r.removedBuf[i] {
			r.prevFinal = append(r.prevFinal, q)
			r.prevFinalDL = append(r.prevFinalDL, r.prevCollapsedDL[i])
		}
	}
	return r.prevFinal, r.prevFinalDL
}

func (r *ResolutionResolver) reasonEntailed(a *Assignments, nogoods *NogoodPropagator, ref ReasonRef) bool {
	if ref == NoReason {
		return true
	}

	if !ref.IsNogood() {
		// Eager ReasonStore slices are immutable throughout Analyze, so scan in place.
		for _, rp := range a.Reasons().Slice(ref) {
			if !r.isPredRedundantDFS(a, nogoods, rp) {
				return false
			}
		}
		return true
	}

	start := len(r.minReasonBuf)
	r.minReasonBuf = nogoods.ResolveReason(ref, r.minReasonBuf)
	end := len(r.minReasonBuf)
	for idx := start; idx < end; idx++ {
		if !r.isPredRedundantDFS(a, nogoods, r.minReasonBuf[idx]) {
			r.minReasonBuf = r.minReasonBuf[:start]
			return false
		}
	}
	r.minReasonBuf = r.minReasonBuf[:start]
	return true
}

func (r *ResolutionResolver) isPredRedundantDFS(a *Assignments, nogoods *NogoodPropagator, p Predicate) bool {
	if p == NoPredicate || p.IsTrueConst() {
		return true
	}
	if p.Kind() == PredEQ {
		return r.isPredRedundantDFS(a, nogoods, PredLowerBound(p.Domain(), p.Value())) &&
			r.isPredRedundantDFS(a, nogoods, PredUpperBound(p.Domain(), p.Value()))
	}

	if state, ok := r.minState.Get(p); ok {
		return state == minStateRedundant
	}

	dl, pos, ok := a.UpdateInfo(p)
	if !ok {
		return false
	}
	if dl == 0 {
		r.minState.Put(p, minStateRedundant)
		return true
	}
	if !r.seenLevel.Contains(int(dl)) {
		r.minState.Put(p, minStateKeep)
		return false
	}
	if r.entailedBySurviving(p) {
		r.minState.Put(p, minStateRedundant)
		return true
	}

	r.minVisited++
	if r.minVisited > maxMinimizeVisited {
		return false
	}

	entry := a.TrailEntryAt(int(pos))
	if entry.IsDecision {
		r.minState.Put(p, minStateKeep)
		return false
	}
	if entry.Reason == NoReason {
		r.minState.Put(p, minStateRedundant)
		return true
	}

	r.minState.Put(p, minStateVisiting)
	if r.reasonEntailed(a, nogoods, entry.Reason) {
		r.minState.Put(p, minStateRedundant)
		return true
	}
	r.minState.Put(p, minStateKeep)
	return false
}

func (r *ResolutionResolver) buildMinSummary() {
	r.byVarSet.Clear()
	r.minCurrDom = NoDomain
	if len(r.currCollapsed) > 0 {
		first := r.currCollapsed[0].Domain()
		r.minCurrDom = first
		for _, p := range r.currCollapsed {
			dom := p.Domain()
			if dom != first {
				r.minCurrDom = NoDomain
			}
			r.ensureByVar(dom)
			if !r.byVarSet.Contains(int(dom)) {
				r.byVarSet.Add(int(dom))
				r.byVar[dom] = varBoundsSummary{}
			}
			r.byVar[dom].add(p)
		}
	}
	for _, p := range r.prevCollapsed {
		dom := p.Domain()
		r.ensureByVar(dom)
		if !r.byVarSet.Contains(int(dom)) {
			r.byVarSet.Add(int(dom))
			r.byVar[dom] = varBoundsSummary{}
		}
		r.byVar[dom].add(p)
	}
}

// summaryWithout returns the varBoundsSummary for dom after removing
// prevCollapsed[skipIdx] (which equals q). For domains distinct from the
// single current-level domain, collapsePrevDL guarantees at most one PredGE,
// one PredLE, and no PredEQ per domain, so removal is O(1).
func (r *ResolutionResolver) summaryWithout(skipIdx int, q Predicate, dom DomainID) varBoundsSummary {
	if dom != r.minCurrDom && r.minCurrDom != NoDomain || (len(r.currCollapsed) == 0) {
		s := r.byVar[dom]
		switch q.Kind() {
		case PredGE:
			s.hasLB = false
			return s
		case PredLE:
			s.hasUB = false
			return s
		case PredNE:
			if s.neCount > 0 && s.neCount < ^uint16(0) {
				s.neCount--
				return s
			}
		}
	}
	var s varBoundsSummary
	for _, p := range r.currCollapsed {
		if p.Domain() == dom {
			s.add(p)
		}
	}
	for i, p := range r.prevCollapsed {
		if i != skipIdx && !r.removedBuf[i] && p.Domain() == dom {
			s.add(p)
		}
	}
	return s
}

func (r *ResolutionResolver) entailedBySurviving(p Predicate) bool {
	dom := p.Domain()
	var s varBoundsSummary
	if dom == r.minSkipDom {
		s = r.minSkipSummary
	} else {
		if !r.byVarSet.Contains(int(dom)) {
			return false
		}
		s = r.byVar[dom]
	}

	v := p.Value()
	switch p.Kind() {
	case PredGE:
		return s.hasLB && s.maxLB >= v
	case PredLE:
		return s.hasUB && s.minUB <= v
	case PredNE:
		if (s.hasLB && v < s.maxLB) || (s.hasUB && v > s.minUB) {
			return true
		}
		if s.neCount == 0 {
			return false
		}
		for _, q := range r.currCollapsed {
			if q == p {
				return true
			}
		}
		for i, q := range r.prevCollapsed {
			if i != r.minSkipIdx && !r.removedBuf[i] && q == p {
				return true
			}
		}
		return false
	}
	return false
}

func (r *ResolutionResolver) collectPredsForVar(
	x DomainID,
	aPreds, bPreds []Predicate,
	dst []Predicate,
) []Predicate {
	for _, p := range aPreds {
		if p.Domain() == x {
			dst = append(dst, p)
		}
	}
	for _, p := range bPreds {
		if p.Domain() == x {
			dst = append(dst, p)
		}
	}
	return dst
}

// computeLearnedLBD counts distinct non-zero decision levels in the learned
// nogood. All predicates in currCollapsed share curDL, so curDL is counted once
// without re-querying Assignments.
func (r *ResolutionResolver) computeLearnedLBD(curDL int32, currCollapsed []Predicate, prevFinalDL []int32) uint32 {
	if len(currCollapsed) == 0 && len(prevFinalDL) == 0 {
		return 0
	}
	r.lbdSet.Clear()
	var count uint32
	if len(currCollapsed) > 0 && curDL > 0 {
		r.lbdSet.Add(int(curDL))
		count++
	}
	for _, dl := range prevFinalDL {
		if dl > 0 && !r.lbdSet.Contains(int(dl)) {
			r.lbdSet.Add(int(dl))
			count++
		}
	}
	if count == 0 {
		return 1
	}
	return count
}

func (r *ResolutionResolver) computeNogoodLBD(a *Assignments, preds []Predicate) uint32 {
	r.lbdSet.Clear()
	var count uint32
	for _, p := range preds {
		dl, _, ok := a.UpdateInfo(p)
		if !ok {
			dl, _, ok = a.UpdateInfo(p.Not())
		}
		if ok && dl > 0 && !r.lbdSet.Contains(int(dl)) {
			r.lbdSet.Add(int(dl))
			count++
		}
	}
	if count == 0 {
		return 1
	}
	return count
}

func (r *ResolutionResolver) pushAssumptionPred(a *Assignments, p Predicate) {
	if p == NoPredicate || p.IsTrueConst() {
		return
	}
	if p.Kind() == PredEQ {
		r.pushAssumptionPred(a, PredLowerBound(p.Domain(), p.Value()))
		r.pushAssumptionPred(a, PredUpperBound(p.Domain(), p.Value()))
		return
	}
	if !r.seen.Add(p) {
		return
	}
	dl, pos, ok := a.UpdateInfo(p)
	if !ok || dl == 0 {
		return
	}
	r.currDL.Push(p, trailHeapKey(a, p, pos))
}

// trailHeapKey assigns lifted predicates (p != trail[pos].Pred) the odd key
// 2*pos+1 ahead of the exact trail entry 2*pos, so weaker lifted predicates are
// resolved away first and the strongest predicate at pos survives if 1UIP stops there.
func trailHeapKey(a *Assignments, p Predicate, pos int32) uint64 {
	key := uint64(pos) << 1
	if a.TrailEntryAt(int(pos)).Pred != p {
		key |= 1
	}
	return key
}

func maxInt32(vals []int32) int32 {
	var maxVal int32
	for _, v := range vals {
		if v > maxVal {
			maxVal = v
		}
	}
	return maxVal
}

func entailedByVarPreds(p Predicate, preds []Predicate) bool {
	k, v := p.Kind(), p.Value()
	for _, q := range preds {
		if predicateEntails(q, k, v) {
			return true
		}
	}
	return false
}

func predicateEntails(q Predicate, kind PredicateKind, val int32) bool {
	qv := q.Value()
	switch kind {
	case PredGE:
		return (q.Kind() == PredGE || q.Kind() == PredEQ) && qv >= val
	case PredLE:
		return (q.Kind() == PredLE || q.Kind() == PredEQ) && qv <= val
	case PredNE:
		switch q.Kind() {
		case PredGE:
			return val < qv
		case PredLE:
			return val > qv
		case PredEQ:
			return val != qv
		case PredNE:
			return qv == val
		}
	}
	return false
}

// matchAssumption maps a resolved decision predicate back to the original
// user assumption, handling both direct matches and PredEQ assumptions whose
// single-bound tightening was stored as PredGE/PredLE when one bound already held.
func matchAssumption(pred, entryPred Predicate, assumptionSet map[Predicate]bool) (Predicate, bool) {
	if assumptionSet[pred] {
		return pred, true
	}
	if assumptionSet[entryPred] {
		return entryPred, true
	}
	eq := PredEqual(entryPred.Domain(), entryPred.Value())
	if assumptionSet[eq] {
		return eq, true
	}
	return NoPredicate, false
}
