package engine

import "fmt"

const (
	minStateUnvisited  uint8 = 0
	minStateKeep       uint8 = 1
	minStateRedundant  uint8 = 2
	minStateVisiting   uint8 = 3
	maxMinimizeVisited int   = 512
)

// ResolutionResolver performs CP-native conflict analysis (1UIP and CPIP) with
// semantic per-variable collapsing, recursive nogood minimization, opportunistic
// LBD updates, and assumption UNSAT-core extraction.
//
// All scratch structures are owned by the resolver and reused across conflicts
// to avoid per-conflict heap allocations on the hot path.
type ResolutionResolver struct {
	currDL       *PredicateHeap
	currSeen     map[Predicate]struct{}
	currVarCount map[DomainID]int

	prevDL    []Predicate
	prevSeen  map[Predicate]struct{}
	seenLevel ResetSet
	maxPrevDL int32

	bumpedVars ResetSet
	lbdSet     ResetSet

	tmpReason     []Predicate
	currList      []Predicate
	currCollapsed []Predicate
	prevCollapsed []Predicate
	prevFinal     []Predicate
	learnedBuf    []Predicate
	sxScratch     []Predicate
	exclScratch   []int32

	// Scratch for semantic collapsing and recursive minimization.
	varOrder     []DomainID
	byVar        map[DomainID]varBoundsSummary
	nePool       []int32
	minState     map[Predicate]uint8
	minReasonBuf []Predicate
	removedBuf   []bool
}

type varBoundsSummary struct {
	hasLB bool
	hasUB bool
	maxLB int32
	minUB int32
}

func (s *varBoundsSummary) add(p Predicate) {
	v := p.Value()
	switch p.Kind() {
	case PredGE:
		if !s.hasLB || v > s.maxLB {
			s.hasLB = true
			s.maxLB = v
		}
	case PredLE:
		if !s.hasUB || v < s.minUB {
			s.hasUB = true
			s.minUB = v
		}
	case PredEQ:
		if !s.hasLB || v > s.maxLB {
			s.hasLB = true
			s.maxLB = v
		}
		if !s.hasUB || v < s.minUB {
			s.hasUB = true
			s.minUB = v
		}
	}
}

// NewResolutionResolver initializes a ResolutionResolver with reusable scratch buffers.
func NewResolutionResolver() *ResolutionResolver {
	return &ResolutionResolver{
		currDL:        NewPredicateHeap(32),
		currSeen:      make(map[Predicate]struct{}, 32),
		currVarCount:  make(map[DomainID]int, 16),
		prevDL:        make([]Predicate, 0, 32),
		prevSeen:      make(map[Predicate]struct{}, 32),
		tmpReason:     make([]Predicate, 0, 32),
		currList:      make([]Predicate, 0, 16),
		currCollapsed: make([]Predicate, 0, 16),
		prevCollapsed: make([]Predicate, 0, 32),
		prevFinal:     make([]Predicate, 0, 32),
		learnedBuf:    make([]Predicate, 0, 32),
		sxScratch:     make([]Predicate, 0, 16),
		exclScratch:   make([]int32, 0, 16),
		varOrder:      make([]DomainID, 0, 16),
		byVar:         make(map[DomainID]varBoundsSummary, 16),
		nePool:        make([]int32, 0, 16),
		minState:      make(map[Predicate]uint8, 64),
		minReasonBuf:  make([]Predicate, 0, 64),
		removedBuf:    make([]bool, 0, 32),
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
	for r.currDL.Len() > 1 {
		top, _ := r.currDL.Peek()
		topPos := int(top.Key >> 1)
		entry := a.TrailEntryAt(topPos)
		if entry.IsDecision {
			break
		}
		if useCPIP && len(r.currVarCount) == 1 && r.canStopCPIP(a, top.Pred.Domain()) {
			break
		}

		r.currDL.Pop()
		delete(r.currSeen, top.Pred)
		dom := top.Pred.Domain()
		r.currVarCount[dom]--
		if r.currVarCount[dom] == 0 {
			delete(r.currVarCount, dom)
		}

		r.expandReason(a, nogoods, entry.Reason, curDL, onBumpVar)
	}

	// Semantically minimize current-level and previous-level predicates.
	currCollapsed := r.collapseCurrDL(a)
	prevCollapsed := r.collapsePrevDL(a, currCollapsed)

	// Recursively eliminate previous-level predicates implied by surviving ones.
	prevFinal := r.minimizePrevDL(a, nogoods, currCollapsed, prevCollapsed)

	btLevel := int(maxDecisionLevel(a, prevFinal))

	// CPIP safety guard: if recursive minimization lowered btLevel such that a
	// multi-predicate CPIP cut would no longer propagate, retain prevCollapsed.
	if useCPIP && len(currCollapsed) > 1 {
		x := currCollapsed[0].Domain()
		r.sxScratch = r.collectPredsForVar(x, currCollapsed, prevFinal, r.sxScratch[:0])
		if !r.willPropagateAt(a, x, r.sxScratch, int32(btLevel)) {
			prevFinal = prevCollapsed
			btLevel = int(maxDecisionLevel(a, prevFinal))
		}
	}

	// Assemble learned nogood with current-level predicates first.
	r.learnedBuf = append(r.learnedBuf[:0], currCollapsed...)
	r.learnedBuf = append(r.learnedBuf, prevFinal...)

	lbd = r.computeLearnedLBD(a, currCollapsed, prevFinal)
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
	r.currDL.Clear()
	clear(r.currSeen)

	push := func(p Predicate) {
		r.pushAssumptionPred(a, p)
	}
	for _, p := range conflict {
		push(p)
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
			push(rp)
		}
	}
	return core
}

func (r *ResolutionResolver) resetScratch() {
	r.currDL.Clear()
	clear(r.currSeen)
	clear(r.currVarCount)
	r.prevDL = r.prevDL[:0]
	clear(r.prevSeen)
	r.seenLevel.Clear()
	r.maxPrevDL = 0
	r.bumpedVars.Clear()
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
		if _, exists := r.prevSeen[p]; exists {
			return
		}
		r.prevSeen[p] = struct{}{}
		r.prevDL = append(r.prevDL, p)
		r.seenLevel.Add(int(dl))
		if dl > r.maxPrevDL {
			r.maxPrevDL = dl
		}
		return
	}

	if _, exists := r.currSeen[p]; exists {
		return
	}
	r.currSeen[p] = struct{}{}
	r.currVarCount[dom]++
	r.currDL.Push(p, trailHeapKey(a, p, pos))
}

func (r *ResolutionResolver) promoteMaxPrevDL(a *Assignments) int32 {
	targetDL := r.maxPrevDL
	r.maxPrevDL = 0
	r.seenLevel.Clear()
	kept := r.prevDL[:0]
	for _, p := range r.prevDL {
		dl, pos, _ := a.UpdateInfo(p)
		if dl == targetDL {
			delete(r.prevSeen, p)
			r.currSeen[p] = struct{}{}
			r.currVarCount[p.Domain()]++
			r.currDL.Push(p, trailHeapKey(a, p, pos))
			continue
		}
		kept = append(kept, p)
		r.seenLevel.Add(int(dl))
		if dl > r.maxPrevDL {
			r.maxPrevDL = dl
		}
	}
	r.prevDL = kept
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
		if ng := nogoods.nogoods[ngID]; ng.learned {
			nogoods.bumpNogood(ng)
			if ng.lbd > 2 {
				if newLBD := r.computeNogoodLBD(a, ng.preds); newLBD < ng.lbd {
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
	for p := range r.currSeen {
		r.sxScratch = append(r.sxScratch, p)
	}
	for _, p := range r.prevDL {
		if p.Domain() == x {
			r.sxScratch = append(r.sxScratch, p)
		}
	}
	return r.willPropagateAt(a, x, r.sxScratch, r.maxPrevDL)
}

// willPropagateAt reports whether the single-variable predicate set sx on x
// will definitely trigger Extended Nogood Propagation after backtracking to btLevel.
func (r *ResolutionResolver) willPropagateAt(
	a *Assignments,
	x DomainID,
	sx []Predicate,
	btLevel int32,
) bool {
	initLB := a.InitLowerBound(x)
	initUB := a.InitUpperBound(x)
	hasLB, hasUB := false, false
	minForb, maxForb := initLB, initUB
	r.exclScratch = r.exclScratch[:0]

	for _, p := range sx {
		v := p.Value()
		switch p.Kind() {
		case PredGE:
			if !hasLB || v > minForb {
				hasLB = true
				minForb = v
			}
		case PredLE:
			if !hasUB || v < maxForb {
				hasUB = true
				maxForb = v
			}
		case PredEQ:
			if !hasLB || v > minForb {
				hasLB = true
				minForb = v
			}
			if !hasUB || v < maxForb {
				hasUB = true
				maxForb = v
			}
		case PredNE:
			r.exclScratch = append(r.exclScratch, v)
		}
	}

	// Keep only unique exclusions inside [minForb, maxForb].
	keptExcl := r.exclScratch[:0]
	for _, d := range r.exclScratch {
		if d >= minForb && d <= maxForb && !containsInt32(keptExcl, d) {
			keptExcl = append(keptExcl, d)
		}
	}
	r.exclScratch = keptExcl

	collapsedCount := len(r.exclScratch)
	if hasLB {
		collapsedCount++
	}
	if hasUB {
		collapsedCount++
	}
	if collapsedCount <= 1 {
		return true
	}
	if int64(maxForb)-int64(minForb) <= smallInteriorRangeLimit {
		return true
	}

	lbAtBT := a.LowerBoundAtLevel(x, btLevel)
	if minForb <= lbAtBT && lbAtBT <= maxForb && !containsInt32(r.exclScratch, lbAtBT) {
		return true
	}
	ubAtBT := a.UpperBoundAtLevel(x, btLevel)
	if minForb <= ubAtBT && ubAtBT <= maxForb && !containsInt32(r.exclScratch, ubAtBT) {
		return true
	}
	return false
}

// collapseCurrDL semantically minimizes the remaining current-level predicates,
// recombining [x >= v] ∧ [x <= v] into a single [x == v] asserting predicate.
func (r *ResolutionResolver) collapseCurrDL(a *Assignments) []Predicate {
	r.currList = r.currList[:0]
	for r.currDL.Len() > 0 {
		entry, _ := r.currDL.Pop()
		r.currList = append(r.currList, entry.Pred)
	}
	r.currCollapsed = r.collapseSlice(a, r.currList, r.currCollapsed[:0], true)
	return r.currCollapsed
}

// collapsePrevDL semantically minimizes prevDL per variable and drops any
// previous-level predicate already entailed by currCollapsed.
func (r *ResolutionResolver) collapsePrevDL(a *Assignments, currCollapsed []Predicate) []Predicate {
	r.prevCollapsed = r.collapseSlice(a, r.prevDL, r.prevCollapsed[:0], false)
	if len(currCollapsed) == 0 || len(r.prevCollapsed) == 0 {
		return r.prevCollapsed
	}

	currDom := currCollapsed[0].Domain()
	kept := r.prevCollapsed[:0]
	for _, p := range r.prevCollapsed {
		if p.Domain() == currDom && entailedByVarPreds(p, currCollapsed) {
			continue
		}
		kept = append(kept, p)
	}
	r.prevCollapsed = kept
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
	clear(r.byVar)
	r.nePool = r.nePool[:0]

	// Pass 1: record tightest LB/UB and unique variable order.
	for _, p := range src {
		dom := p.Domain()
		s, exists := r.byVar[dom]
		if !exists {
			r.varOrder = append(r.varOrder, dom)
		}
		s.add(p)
		r.byVar[dom] = s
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

		neStart := len(r.nePool)
		for _, p := range src {
			if p.Domain() != dom || p.Kind() != PredNE {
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

// minimizePrevDL runs memoized recursive minimization over prevCollapsed,
// dropping any non-decision predicate whose explanation chain is fully entailed
// by root facts and the remaining surviving predicates.
func (r *ResolutionResolver) minimizePrevDL(
	a *Assignments,
	nogoods *NogoodPropagator,
	currCollapsed []Predicate,
	prevCollapsed []Predicate,
) []Predicate {
	if len(prevCollapsed) == 0 {
		return prevCollapsed
	}

	if cap(r.removedBuf) < len(prevCollapsed) {
		r.removedBuf = make([]bool, len(prevCollapsed))
	} else {
		r.removedBuf = r.removedBuf[:len(prevCollapsed)]
		clear(r.removedBuf)
	}

	r.buildMinSummary(currCollapsed, prevCollapsed)
	clear(r.minState)

	for i, q := range prevCollapsed {
		dl, pos, ok := a.UpdateInfo(q)
		if !ok || dl == 0 {
			r.removedBuf[i] = true
			continue
		}
		entry := a.TrailEntryAt(int(pos))
		if entry.IsDecision {
			continue
		}
		if entry.Reason == NoReason {
			r.removedBuf[i] = true
			r.rebuildMinSummaryForVar(q.Domain(), currCollapsed, prevCollapsed)
			clear(r.minState)
			continue
		}

		visited := 0
		if r.reasonEntailed(a, nogoods, entry.Reason, i, q.Domain(), currCollapsed, prevCollapsed, &visited) {
			r.removedBuf[i] = true
			r.rebuildMinSummaryForVar(q.Domain(), currCollapsed, prevCollapsed)
			clear(r.minState)
		}
	}

	r.prevFinal = r.prevFinal[:0]
	for i, q := range prevCollapsed {
		if !r.removedBuf[i] {
			r.prevFinal = append(r.prevFinal, q)
		}
	}
	return r.prevFinal
}

func (r *ResolutionResolver) reasonEntailed(
	a *Assignments,
	nogoods *NogoodPropagator,
	ref ReasonRef,
	skipIdx int,
	skipDom DomainID,
	currCollapsed []Predicate,
	prevCollapsed []Predicate,
	visited *int,
) bool {
	if ref == NoReason {
		return true
	}

	start := len(r.minReasonBuf)
	if ref.IsNogood() {
		r.minReasonBuf = nogoods.ResolveReason(ref, r.minReasonBuf)
	} else {
		r.minReasonBuf = append(r.minReasonBuf, a.Reasons().Slice(ref)...)
	}
	end := len(r.minReasonBuf)
	for idx := start; idx < end; idx++ {
		rp := r.minReasonBuf[idx]
		if !r.isPredRedundantDFS(a, nogoods, rp, skipIdx, skipDom, currCollapsed, prevCollapsed, visited) {
			r.minReasonBuf = r.minReasonBuf[:start]
			return false
		}
	}
	r.minReasonBuf = r.minReasonBuf[:start]
	return true
}

func (r *ResolutionResolver) isPredRedundantDFS(
	a *Assignments,
	nogoods *NogoodPropagator,
	p Predicate,
	skipIdx int,
	skipDom DomainID,
	currCollapsed []Predicate,
	prevCollapsed []Predicate,
	visited *int,
) bool {
	if p == NoPredicate || p.IsTrueConst() {
		return true
	}
	if p.Kind() == PredEQ {
		return r.isPredRedundantDFS(a, nogoods, PredLowerBound(p.Domain(), p.Value()), skipIdx, skipDom, currCollapsed, prevCollapsed, visited) &&
			r.isPredRedundantDFS(a, nogoods, PredUpperBound(p.Domain(), p.Value()), skipIdx, skipDom, currCollapsed, prevCollapsed, visited)
	}

	if state := r.minState[p]; state != minStateUnvisited {
		return state == minStateRedundant
	}

	dl, pos, ok := a.UpdateInfo(p)
	if !ok {
		return false
	}
	if dl == 0 {
		r.minState[p] = minStateRedundant
		return true
	}
	if !r.seenLevel.Contains(int(dl)) {
		r.minState[p] = minStateKeep
		return false
	}
	if r.entailedBySurviving(p, skipIdx, skipDom, currCollapsed, prevCollapsed) {
		r.minState[p] = minStateRedundant
		return true
	}

	*visited++
	if *visited > maxMinimizeVisited {
		return false
	}

	entry := a.TrailEntryAt(int(pos))
	if entry.IsDecision {
		r.minState[p] = minStateKeep
		return false
	}
	if entry.Reason == NoReason {
		r.minState[p] = minStateRedundant
		return true
	}

	r.minState[p] = minStateVisiting
	if r.reasonEntailed(a, nogoods, entry.Reason, skipIdx, skipDom, currCollapsed, prevCollapsed, visited) {
		r.minState[p] = minStateRedundant
		return true
	}
	r.minState[p] = minStateKeep
	return false
}

func (r *ResolutionResolver) buildMinSummary(currCollapsed, prevCollapsed []Predicate) {
	clear(r.byVar)
	addAll := func(preds []Predicate) {
		for _, p := range preds {
			dom := p.Domain()
			s := r.byVar[dom]
			s.add(p)
			r.byVar[dom] = s
		}
	}
	addAll(currCollapsed)
	addAll(prevCollapsed)
}

func (r *ResolutionResolver) rebuildMinSummaryForVar(dom DomainID, currCollapsed, prevCollapsed []Predicate) {
	var s varBoundsSummary
	hasAny := false
	update := func(p Predicate) {
		if p.Domain() != dom {
			return
		}
		hasAny = true
		s.add(p)
	}
	for _, p := range currCollapsed {
		update(p)
	}
	for i, p := range prevCollapsed {
		if !r.removedBuf[i] {
			update(p)
		}
	}
	if hasAny {
		r.byVar[dom] = s
	} else {
		delete(r.byVar, dom)
	}
}

func (r *ResolutionResolver) entailedBySurviving(
	p Predicate,
	skipIdx int,
	skipDom DomainID,
	currCollapsed []Predicate,
	prevCollapsed []Predicate,
) bool {
	dom := p.Domain()
	// For variables other than the candidate being tested, check O(1) bounds
	// summary first before checking exact NE matches.
	if dom != skipDom {
		s, exists := r.byVar[dom]
		if !exists {
			return false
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
			for _, q := range currCollapsed {
				if q == p {
					return true
				}
			}
			for i, q := range prevCollapsed {
				if !r.removedBuf[i] && q == p {
					return true
				}
			}
			return false
		}
		return false
	}

	// For skipDom itself, check surviving predicates excluding prevCollapsed[skipIdx].
	v := p.Value()
	check := func(q Predicate) bool {
		if q.Domain() != dom {
			return false
		}
		return predicateEntails(q, p.Kind(), v)
	}
	for _, q := range currCollapsed {
		if check(q) {
			return true
		}
	}
	for i, q := range prevCollapsed {
		if i == skipIdx || r.removedBuf[i] {
			continue
		}
		if check(q) {
			return true
		}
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

func (r *ResolutionResolver) computeLearnedLBD(a *Assignments, currCollapsed, prevFinal []Predicate) uint32 {
	if len(currCollapsed) == 0 && len(prevFinal) == 0 {
		return 0
	}
	r.lbdSet.Clear()
	var count uint32
	if len(currCollapsed) > 0 {
		dl, _, ok := a.UpdateInfo(currCollapsed[0])
		if ok && dl > 0 {
			r.lbdSet.Add(int(dl))
			count++
		}
	}
	for _, p := range prevFinal {
		dl, _, ok := a.UpdateInfo(p)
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
	dl, pos, ok := a.UpdateInfo(p)
	if !ok || dl == 0 {
		return
	}
	if _, exists := r.currSeen[p]; exists {
		return
	}
	r.currSeen[p] = struct{}{}
	r.currDL.Push(p, trailHeapKey(a, p, pos))
}

func trailHeapKey(a *Assignments, p Predicate, pos int32) uint64 {
	key := uint64(pos) << 1
	if a.TrailEntryAt(int(pos)).Pred != p {
		key |= 1
	}
	return key
}

func maxDecisionLevel(a *Assignments, preds []Predicate) int32 {
	var maxDL int32
	for _, p := range preds {
		if dl, _, ok := a.UpdateInfo(p); ok && dl > maxDL {
			maxDL = dl
		}
	}
	return maxDL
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
