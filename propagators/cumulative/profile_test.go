package cumulative

import (
	"fmt"
	"math"
	"math/rand"
	"slices"
	"strings"
	"testing"
	"unsafe"

	"github.com/rhartert/yacs/engine"
	"github.com/rhartert/yacs/propagators"
)

func TestProfileInitAndWatchLifecycle(t *testing.T) {
	if got := unsafe.Sizeof(taskState{}); got != 64 {
		t.Fatalf("unsafe.Sizeof(taskState{}) = %d, want 64", got)
	}

	t.Run("nil profile rejected", func(t *testing.T) {
		s := engine.NewSolver()
		if err := s.AddPropagator(NewTimeTableGHSWithProfile(nil)); err == nil {
			t.Fatal("expected error for TimeTableGHS with nil Profile")
		}
		if err := s.AddPropagator(NewTimeTableDisjunctiveWithProfile(nil)); err == nil {
			t.Fatal("expected error for TimeTableDisjunctive with nil Profile")
		}
	})

	t.Run("negative duration rejected", func(t *testing.T) {
		s := engine.NewSolver()
		st := s.NewIntVar(0, 5)
		prof := NewProfile([]Task{{Start: st, Duration: -1, Demand: engine.ConstVar(1)}}, engine.ConstVar(2))
		if err := s.AddPropagator(NewTimeTableGHSWithProfile(prof)); err == nil {
			t.Fatal("expected error for negative duration")
		}
	})

	t.Run("idempotent dual Init filters inert tasks once", func(t *testing.T) {
		s := engine.NewSolver()
		s0 := s.NewIntVar(0, 4)
		s1 := s.NewIntVar(0, 4)
		s2 := s.NewIntVar(0, 4)
		s3 := s.NewIntVar(0, 4)
		zeroDem := s.NewIntVar(-2, 0)
		prof := NewProfile([]Task{
			{Start: s0, Duration: 0, Demand: engine.ConstVar(3)},
			{Start: s1, Duration: 2, Demand: zeroDem},
			{Start: s2, Duration: 2, Demand: engine.ConstVar(2)},
			{Start: s3, Duration: 3, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(4))
		ghs := NewTimeTableGHSWithProfile(prof)
		ttdr := NewTimeTableDisjunctiveWithProfile(prof)
		if err := s.AddPropagator(ghs); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(ttdr); err != nil {
			t.Fatal(err)
		}
		if !prof.initialized || len(prof.tasks) != 2 {
			t.Fatalf("initialized=%v len(tasks)=%d, want (true, 2)", prof.initialized, len(prof.tasks))
		}
	})

	t.Run("cross-solver sharing rejected", func(t *testing.T) {
		s1 := engine.NewSolver()
		s2 := engine.NewSolver()
		st := s1.NewIntVar(0, 5)
		prof := NewProfile([]Task{{Start: st, Duration: 2, Demand: engine.ConstVar(1)}}, engine.ConstVar(2))
		if err := s1.AddPropagator(NewTimeTableGHSWithProfile(prof)); err != nil {
			t.Fatal(err)
		}
		if err := s2.AddPropagator(NewTimeTableDisjunctiveWithProfile(prof)); err == nil {
			t.Fatal("expected error when sharing Profile across different solvers")
		}
	})
}

func TestProfileHeightAndCoverCache(t *testing.T) {
	s := engine.NewSolver()
	// 40 root-entailed/non-root tasks covering t=10 plus 1 task on [12, 14), leaving a zero gap [11, 12).
	tasks := make([]Task, 0, 41)
	var assump []engine.Predicate
	for i := range 20 {
		st := s.NewIntVar(9, 10)
		assump = append(assump, st.GE(10))
		tasks = append(tasks, Task{Start: st, Duration: 1, Demand: engine.ConstVar(int32(1 + i%3))})
	}
	for i := range 20 {
		st := s.NewIntVar(10, 10)
		tasks = append(tasks, Task{Start: st, Duration: 1, Demand: engine.ConstVar(int32(1 + i%2))})
	}
	tasks = append(tasks, Task{Start: s.NewIntVar(12, 12), Duration: 2, Demand: engine.ConstVar(5)})
	prof := NewProfile(tasks, engine.ConstVar(200))

	var checked bool
	driver := &benchDriverProp{inner: NewTimeTableGHSWithProfile(prof)}
	driver.fn = func(ctx *engine.PropagationContext) bool {
		for i := range 20 {
			if ctx.LowerBound(tasks[i].Start) < 10 {
				return true
			}
		}
		st, ok := prof.sync(ctx, 200, nil)
		if !ok || st == syncOverload {
			return false
		}
		if got := prof.heightAt(9); got != 0 {
			t.Fatalf("heightAt(9)=%d, want 0", got)
		}
		if got := prof.heightAt(11); got != 0 {
			t.Fatalf("heightAt(11)=%d, want 0", got)
		}
		if got := prof.heightAt(12); got != 5 {
			t.Fatalf("heightAt(12)=%d, want 5", got)
		}
		if got := prof.heightAt(14); got != 0 {
			t.Fatalf("heightAt(14)=%d, want 0", got)
		}
		if got := prof.minHeightClosed(10, 12); got != 0 {
			t.Fatalf("minHeightClosed(10,12)=%d, want 0", got)
		}
		if got := prof.minHeightClosed(12, 13); got != 5 {
			t.Fatalf("minHeightClosed(12,13)=%d, want 5", got)
		}
		if got := prof.minHeightClosed(9, 10); got != 0 {
			t.Fatalf("minHeightClosed(9,10)=%d, want 0", got)
		}

		// Empty profile edge check via temporary swap.
		saved := prof.segs
		prof.segs = nil
		if prof.heightAt(10) != 0 || prof.minHeightClosed(10, 10) != 0 {
			t.Fatal("expected 0 height on empty profile")
		}
		prof.segs = saved

		segIdx := firstSegEndingAfter(prof.segs, 10)
		wantSum := prof.heightAt(10)
		c0, s0 := prof.collectCoveringSubsetCached(excludeNone, excludeNone, segIdx, prof.segs[segIdx].start, math.MaxInt64)
		if len(c0) != 40 || s0 != wantSum {
			t.Fatalf("0-excl cover len=%d sum=%d, want (40, %d)", len(c0), s0, wantSum)
		}
		// Verify ordering: root-entailed (20..39) before non-root (0..19), higher demand first.
		for k := 1; k < len(c0); k++ {
			a, b := c0[k-1], c0[k]
			aRoot := prof.state[a].flags&flagProfRoot != 0
			bRoot := prof.state[b].flags&flagProfRoot != 0
			if !aRoot && bRoot {
				t.Fatalf("cover ordering put non-root %d before root %d", a, b)
			}
			if aRoot == bRoot && prof.state[a].profDem < prof.state[b].profDem {
				t.Fatalf("cover ordering put lower demand %d before %d", a, b)
			}
		}

		// 1-exclusion and 2-exclusion queries must hit cache without bumping coverCacheGen.
		genBefore := prof.coverCacheGen
		c1, s1 := prof.collectCoveringSubsetCached(20, excludeNone, segIdx, prof.segs[segIdx].start, math.MaxInt64)
		if len(c1) != 39 || s1 != wantSum-int64(prof.state[20].profDem) || slices.Contains(c1, 20) {
			t.Fatalf("1-excl cover mismatch: len=%d sum=%d", len(c1), s1)
		}
		c2, s2 := prof.collectCoveringSubsetCached(20, 0, segIdx, prof.segs[segIdx].start, math.MaxInt64)
		want2 := wantSum - int64(prof.state[20].profDem) - int64(prof.state[0].profDem)
		if len(c2) != 38 || s2 != want2 || slices.Contains(c2, 20) || slices.Contains(c2, 0) {
			t.Fatalf("2-excl cover mismatch: len=%d sum=%d", len(c2), s2)
		}
		if prof.coverCacheGen != genBefore {
			t.Fatalf("coverCacheGen changed during cached queries: %d -> %d", genBefore, prof.coverCacheGen)
		}
		checked = true
		return true
	}
	if err := s.AddPropagator(driver); err != nil {
		t.Fatal(err)
	}
	if st, _ := s.SolveWithAssumptions(assump); st != engine.Satisfiable {
		t.Fatalf("status=%v, want Satisfiable", st)
	}
	if !checked {
		t.Fatal("driver check did not run")
	}
}

func TestSharedProfileGHSAndTTDRReuseAndConsistency(t *testing.T) {
	t.Run("TTDR hits syncClean right after GHS without rebuilding", func(t *testing.T) {
		s := engine.NewSolver()
		tasks := []Task{
			{Start: s.NewIntVar(1, 2), Duration: 4, Demand: engine.ConstVar(2)},
			{Start: s.NewIntVar(0, 6), Duration: 3, Demand: engine.ConstVar(2)},
			{Start: s.NewIntVar(0, 6), Duration: 2, Demand: engine.ConstVar(1)},
		}
		prof := NewProfile(tasks, engine.ConstVar(3))
		ghs := NewTimeTableGHSWithProfile(prof)
		ttdr := NewTimeTableDisjunctiveWithProfile(prof)
		if err := s.AddPropagator(ghs); err != nil {
			t.Fatal(err)
		}
		verAfterGHS := prof.version
		if err := s.AddPropagator(ttdr); err != nil {
			t.Fatal(err)
		}
		if prof.version != verAfterGHS {
			t.Fatalf("TTDR bumped prof.version %d -> %d after clean GHS sync", verAfterGHS, prof.version)
		}
	})

	t.Run("GHS sees bounds after external TTDR sync updates profile", func(t *testing.T) {
		s := engine.NewSolver()
		a := s.NewIntVar(0, 2) // MP when tightened to >= 2: [2, 5)
		b := s.NewIntVar(1, 6) // pushed >= 5 once a has MP [2, 5)
		prof := NewProfile([]Task{
			{Start: a, Duration: 3, Demand: engine.ConstVar(3)},
			{Start: b, Duration: 2, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(4))
		ghs := NewTimeTableGHSWithProfile(prof)
		ttdr := NewTimeTableDisjunctiveWithProfile(prof)
		attachTimeTableVerifier(t, ghs)
		ttdrTestAttachVerifier(t, ttdr)
		if err := s.AddPropagator(ghs); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(ttdr); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{a.GE(2), b.LE(4)}); st != engine.Unsatisfiable {
			t.Fatalf("status=%v, want Unsatisfiable", st)
		}
		if s.Statistics().Decisions != 0 {
			t.Fatalf("decisions=%d, want 0", s.Statistics().Decisions)
		}
		// Force external sync path directly via driver: update prof via sync before GHS runs.
		s2 := engine.NewSolver()
		x := s2.NewIntVar(0, 3)
		y := s2.NewIntVar(1, 6)
		prof2 := NewProfile([]Task{
			{Start: x, Duration: 4, Demand: engine.ConstVar(3)},
			{Start: y, Duration: 2, Demand: engine.ConstVar(2)},
		}, engine.ConstVar(4))
		ghs2 := NewTimeTableGHSWithProfile(prof2)
		var sawYGe5 bool
		driver := &benchDriverProp{inner: ghs2}
		driver.fn = func(ctx *engine.PropagationContext) bool {
			if ctx.LowerBound(x) >= 2 {
				if _, ok := prof2.sync(ctx, 4, nil); !ok {
					return false
				}
			}
			if !ghs2.Propagate(ctx) {
				return false
			}
			sawYGe5 = ctx.LowerBound(y) >= 5
			return true
		}
		if err := s2.AddPropagator(driver); err != nil {
			t.Fatal(err)
		}
		if st, _ := s2.SolveWithAssumptions([]engine.Predicate{x.GE(2)}); st != engine.Satisfiable {
			t.Fatalf("status=%v, want Satisfiable", st)
		}
		if !sawYGe5 {
			t.Fatal("GHS missed filtering y >= 5 after external prof.sync updated profile")
		}
	})

	t.Run("empty-profile TTDR static-pair push still fires with shared Profile", func(t *testing.T) {
		s := engine.NewSolver()
		a := s.NewIntVar(0, 3) // dur 3 => moi=[2,3], freeDur=3, extOnly=true
		b := s.NewIntVar(0, 4) // dur 4 => est=0<=2, freeEct=4>3 => b >= 3
		prof := NewProfile([]Task{
			{Start: a, Duration: 3, Demand: engine.ConstVar(3)},
			{Start: b, Duration: 4, Demand: engine.ConstVar(3)},
		}, engine.ConstVar(4))
		ghs := NewTimeTableGHSWithProfile(prof)
		ttdr := NewTimeTableDisjunctiveWithProfile(prof)
		attachTimeTableVerifier(t, ghs)
		ttdrTestAttachVerifier(t, ttdr)
		if err := s.AddPropagator(ghs); err != nil {
			t.Fatal(err)
		}
		if len(prof.segs) != 0 {
			t.Fatalf("expected empty profile after GHS, got %v", prof.segs)
		}
		if err := s.AddPropagator(ttdr); err != nil {
			t.Fatal(err)
		}
		if st, _ := s.SolveWithAssumptions([]engine.Predicate{b.LE(2)}); st != engine.Unsatisfiable {
			t.Fatalf("expected empty-profile TTDR push [b >= 3], got status=%v", st)
		}
		if s.Statistics().Decisions != 0 {
			t.Fatalf("decisions=%d, want 0", s.Statistics().Decisions)
		}
	})
}

type profileTaskSpec struct {
	lb, ub, dur, dem int32
}

type profileVarTaskSpec struct {
	slb, sub, dur, dlb, dub int32
}

func profileEncodeSol(vals []int32) string {
	var b strings.Builder
	for i, v := range vals {
		if i > 0 {
			b.WriteByte(',')
		}
		fmt.Fprintf(&b, "%d", v)
	}
	return b.String()
}

func profileBruteForce(specs []profileTaskSpec, capVal int32) map[string]struct{} {
	out := make(map[string]struct{})
	n := len(specs)
	vals := make([]int32, n)
	durs := make([]int32, n)
	dems := make([]int32, n)
	for i, sp := range specs {
		durs[i] = sp.dur
		dems[i] = sp.dem
	}
	var rec func(i int)
	rec = func(i int) {
		if i == n {
			if checkCumulativeSchedule(vals, durs, dems, capVal) {
				out[profileEncodeSol(vals)] = struct{}{}
			}
			return
		}
		for s := specs[i].lb; s <= specs[i].ub; s++ {
			vals[i] = s
			rec(i + 1)
		}
	}
	rec(0)
	return out
}

func profileVarBruteForce(specs []profileVarTaskSpec, capLB, capUB int32) map[string]struct{} {
	out := make(map[string]struct{})
	n := len(specs)
	vals := make([]int32, 2*n+1)
	starts := make([]int32, n)
	durs := make([]int32, n)
	dems := make([]int32, n)
	for i, sp := range specs {
		durs[i] = sp.dur
	}
	var rec func(i int)
	rec = func(i int) {
		if i == n {
			for c := capLB; c <= capUB; c++ {
				if checkCumulativeSchedule(starts, durs, dems, c) {
					vals[2*n] = c
					out[profileEncodeSol(vals)] = struct{}{}
				}
			}
			return
		}
		for s := specs[i].slb; s <= specs[i].sub; s++ {
			starts[i] = s
			vals[2*i] = s
			for d := specs[i].dlb; d <= specs[i].dub; d++ {
				dems[i] = d
				vals[2*i+1] = d
				rec(i + 1)
			}
		}
	}
	rec(0)
	return out
}

func TestSharedProfileGHSAndTTDRBruteForceOracles(t *testing.T) {
	t.Run("constant demands", func(t *testing.T) {
		rng := rand.New(rand.NewSource(701))
		for trial := range 60 {
			n := 2 + rng.Intn(4)
			specs := make([]profileTaskSpec, n)
			for i := range n {
				lb := int32(rng.Intn(4))
				ub := lb + int32(rng.Intn(5))
				specs[i] = profileTaskSpec{
					lb:  lb,
					ub:  ub,
					dur: int32(rng.Intn(4)),
					dem: int32(rng.Intn(4)),
				}
			}
			capVal := int32(rng.Intn(6))
			want := profileBruteForce(specs, capVal)

			s := engine.NewSolver()
			tasks := make([]Task, n)
			vars := make([]engine.IntVar, n)
			for i, sp := range specs {
				vars[i] = s.NewIntVar(sp.lb, sp.ub)
				tasks[i] = Task{Start: vars[i], Duration: sp.dur, Demand: engine.ConstVar(sp.dem)}
			}
			prof := NewProfile(tasks, engine.ConstVar(capVal))
			ghs := NewTimeTableGHSWithProfile(prof)
			ttdr := NewTimeTableDisjunctiveWithProfile(prof)
			attachTimeTableVerifier(t, ghs)
			ttdrTestAttachVerifier(t, ttdr)
			if err := s.AddPropagator(ghs); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}
			if err := s.AddPropagator(ttdr); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}

			got := make(map[string]struct{})
			st := s.SolveAll(vars, func(sol engine.Solution) bool {
				vals := make([]int32, n)
				for i, v := range vars {
					vals[i] = sol.Value(v)
				}
				got[profileEncodeSol(vals)] = struct{}{}
				return true
			})
			if len(want) == 0 && st != engine.Unsatisfiable {
				t.Fatalf("trial %d: got status %v, want Unsatisfiable", trial, st)
			}
			if len(want) > 0 && st != engine.Satisfiable {
				t.Fatalf("trial %d: got status %v, want Satisfiable", trial, st)
			}
			if len(got) != len(want) {
				t.Fatalf("trial %d: got %d solutions, want %d", trial, len(got), len(want))
			}
			for key := range want {
				if _, ok := got[key]; !ok {
					t.Fatalf("trial %d: missing valid solution %s", trial, key)
				}
			}
		}
	})

	t.Run("variable demands and capacity", func(t *testing.T) {
		rng := rand.New(rand.NewSource(702))
		for trial := range 60 {
			n := 2 + rng.Intn(2)
			specs := make([]profileVarTaskSpec, n)
			for i := range n {
				slb := int32(rng.Intn(3))
				sub := slb + int32(rng.Intn(3))
				dlb := int32(rng.Intn(3))
				dub := dlb + int32(rng.Intn(3))
				specs[i] = profileVarTaskSpec{
					slb: slb, sub: sub,
					dur: int32(rng.Intn(3)),
					dlb: dlb, dub: dub,
				}
			}
			capLB := int32(rng.Intn(3))
			capUB := capLB + int32(rng.Intn(4))
			want := profileVarBruteForce(specs, capLB, capUB)

			s := engine.NewSolver()
			tasks := make([]Task, n)
			vars := make([]engine.IntVar, 0, 2*n+1)
			for i, sp := range specs {
				sv := s.NewIntVar(sp.slb, sp.sub)
				dv := s.NewIntVar(sp.dlb, sp.dub)
				vars = append(vars, sv, dv)
				tasks[i] = Task{Start: sv, Duration: sp.dur, Demand: dv}
			}
			capVar := s.NewIntVar(capLB, capUB)
			vars = append(vars, capVar)
			prof := NewProfile(tasks, capVar)
			ghs := NewTimeTableGHSWithProfile(prof)
			ttdr := NewTimeTableDisjunctiveWithProfile(prof)
			attachTimeTableVerifier(t, ghs)
			ttdrTestAttachVerifier(t, ttdr)
			if err := s.AddPropagator(ghs); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}
			if err := s.AddPropagator(ttdr); err != nil {
				t.Fatalf("trial %d: %v", trial, err)
			}

			got := make(map[string]struct{})
			st := s.SolveAll(vars, func(sol engine.Solution) bool {
				vals := make([]int32, len(vars))
				for i, v := range vars {
					vals[i] = sol.Value(v)
				}
				got[profileEncodeSol(vals)] = struct{}{}
				return true
			})
			if len(want) == 0 && st != engine.Unsatisfiable {
				t.Fatalf("trial %d: got status %v, want Unsatisfiable", trial, st)
			}
			if len(want) > 0 && st != engine.Satisfiable {
				t.Fatalf("trial %d: got status %v, want Satisfiable", trial, st)
			}
			if len(got) != len(want) {
				t.Fatalf("trial %d: got %d solutions, want %d", trial, len(got), len(want))
			}
		}
	})

	t.Run("shared affine and negated views", func(t *testing.T) {
		s := engine.NewSolver()
		base := s.NewIntVar(0, 6)
		dBase := s.NewIntVar(1, 3)
		cBase := s.NewIntVar(-6, -2)
		tasks := []Task{
			{Start: base, Duration: 3, Demand: dBase},
			{Start: base.OffsetBy(2), Duration: 2, Demand: engine.ConstVar(2)},
			{Start: base.Negate().OffsetBy(8), Duration: 3, Demand: dBase},
		}
		capVar := cBase.Negate()
		prof := NewProfile(tasks, capVar)
		ghs := NewTimeTableGHSWithProfile(prof)
		ttdr := NewTimeTableDisjunctiveWithProfile(prof)
		attachTimeTableVerifier(t, ghs)
		ttdrTestAttachVerifier(t, ttdr)
		if err := s.AddPropagator(ghs); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(ttdr); err != nil {
			t.Fatal(err)
		}
		vars := []engine.IntVar{base, dBase, cBase}
		var got int
		st := s.SolveAll(vars, func(sol engine.Solution) bool {
			got++
			b, d, c := sol.Value(base), sol.Value(dBase), -sol.Value(cBase)
			if !checkCumulativeSchedule([]int32{b, b + 2, -b + 8}, []int32{3, 2, 3}, []int32{d, 2, d}, c) {
				t.Fatalf("invalid solution b=%d d=%d cap=%d", b, d, c)
			}
			return true
		})
		if st != engine.Satisfiable || got == 0 {
			t.Fatalf("status=%v got=%d", st, got)
		}
	})

	t.Run("mini RCPSP optimum differential", func(t *testing.T) {
		solve := func(mode string) int32 {
			opts := engine.DefaultOptions
			opts.UseCPIP = true
			s := engine.NewSolver(opts)
			durs := []int32{3, 4, 2, 3, 5, 2, 3}
			dems := []int32{2, 3, 2, 1, 2, 3, 2}
			const capVal = int32(4)
			const hor = int32(22)
			starts := make([]engine.IntVar, len(durs))
			tasks := make([]Task, len(durs))
			for i := range durs {
				starts[i] = s.NewIntVar(0, hor-durs[i])
				tasks[i] = Task{Start: starts[i], Duration: durs[i], Demand: engine.ConstVar(dems[i])}
			}
			ms := s.NewIntVar(0, hor)
			edges := [][2]int{{0, 2}, {0, 3}, {1, 4}, {2, 5}, {3, 5}, {4, 6}}
			for _, e := range edges {
				if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[e[0]], starts[e[1]].Negate()}, -durs[e[0]])); err != nil {
					t.Fatal(err)
				}
			}
			for i := range durs {
				if err := s.AddPropagator(propagators.NewLinearLE([]engine.IntVar{starts[i], ms.Negate()}, -durs[i])); err != nil {
					t.Fatal(err)
				}
			}
			switch mode {
			case "ghs":
				if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(capVal))); err != nil {
					t.Fatal(err)
				}
			case "unshared":
				if err := s.AddPropagator(NewTimeTableGHS(tasks, engine.ConstVar(capVal))); err != nil {
					t.Fatal(err)
				}
				if err := s.AddPropagator(NewTimeTableDisjunctive(tasks, engine.ConstVar(capVal))); err != nil {
					t.Fatal(err)
				}
			case "shared":
				prof := NewProfile(tasks, engine.ConstVar(capVal))
				if err := s.AddPropagator(NewTimeTableGHSWithProfile(prof)); err != nil {
					t.Fatal(err)
				}
				if err := s.AddPropagator(NewTimeTableDisjunctiveWithProfile(prof)); err != nil {
					t.Fatal(err)
				}
			}
			st := s.Minimize(ms, nil)
			if st != engine.Satisfiable {
				t.Fatalf("mode %s status=%v, want Satisfiable", mode, st)
			}
			sol := s.Solution()
			opt := sol.Value(ms)
			for _, e := range edges {
				if sol.Value(starts[e[0]])+durs[e[0]] > sol.Value(starts[e[1]]) {
					t.Fatalf("mode %s precedence violated", mode)
				}
			}
			startsSol := make([]int32, len(durs))
			for i := range durs {
				startsSol[i] = sol.Value(starts[i])
			}
			if !checkCumulativeSchedule(startsSol, durs, dems, capVal) {
				t.Fatalf("mode %s resource overloaded", mode)
			}
			return opt
		}
		optGHS := solve("ghs")
		optUnshared := solve("unshared")
		optShared := solve("shared")
		if optGHS != optUnshared || optGHS != optShared {
			t.Fatalf("opt mismatch: ghs=%d unshared=%d shared=%d", optGHS, optUnshared, optShared)
		}
	})
	t.Run("backtrack restart and assumption stress", func(t *testing.T) {
		rng := rand.New(rand.NewSource(703))
		opts := engine.DefaultOptions
		opts.UseCPIP = true
		opts.InitialRestartConflicts = 8
		opts.RestartConflictsInc = 8
		s := engine.NewSolver(opts)
		const n = 10
		tasks := make([]Task, n)
		starts := make([]engine.IntVar, n)
		for i := range n {
			starts[i] = s.NewIntVar(0, 14)
			tasks[i] = Task{Start: starts[i], Duration: int32(2 + rng.Intn(4)), Demand: engine.ConstVar(int32(1 + rng.Intn(3)))}
		}
		prof := NewProfile(tasks, engine.ConstVar(4))
		ghs := NewTimeTableGHSWithProfile(prof)
		ttdr := NewTimeTableDisjunctiveWithProfile(prof)
		attachTimeTableVerifier(t, ghs)
		ttdrTestAttachVerifier(t, ttdr)
		if err := s.AddPropagator(ghs); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(ttdr); err != nil {
			t.Fatal(err)
		}
		for range 12 {
			i := rng.Intn(n)
			val := int32(rng.Intn(12))
			st, _ := s.SolveWithAssumptions([]engine.Predicate{starts[i].LE(val)})
			if st == engine.Satisfiable {
				sol := s.Solution()
				startsSol := make([]int32, n)
				dursSol := make([]int32, n)
				demsSol := make([]int32, n)
				for idx, tk := range tasks {
					startsSol[idx] = sol.Value(tk.Start)
					dursSol[idx] = tk.Duration
					demsSol[idx] = sol.Value(tk.Demand)
				}
				if !checkCumulativeSchedule(startsSol, dursSol, demsSol, 4) {
					t.Fatalf("overloaded solution")
				}
			}
		}
	})
}

func TestSharedProfileGHSAndTTDRSteadyStateZeroAlloc(t *testing.T) {
	s, ghs, ttdr := buildSharedZeroAllocScenario(30)
	if err := s.AddPropagator(ttdr); err != nil {
		t.Fatal(err)
	}
	var runCtx *engine.PropagationContext
	driver := &benchDriverProp{inner: ghs}
	driver.fn = func(ctx *engine.PropagationContext) bool {
		runCtx = ctx
		return ghs.Propagate(ctx) && ttdr.Propagate(ctx)
	}
	if err := s.AddPropagator(driver); err != nil {
		t.Fatal(err)
	}
	if runCtx == nil {
		t.Fatal("failed to capture propagation context")
	}
	if !ghs.Propagate(runCtx) || !ttdr.Propagate(runCtx) {
		t.Fatal("warmup failed")
	}
	allocs := testing.AllocsPerRun(50, func() {
		if !ghs.Propagate(runCtx) || !ttdr.Propagate(runCtx) {
			t.Fatal("unexpected conflict")
		}
	})
	if allocs != 0 {
		t.Fatalf("steady-state shared GHS+TTDR allocs = %v, want 0", allocs)
	}
}

func buildSharedZeroAllocScenario(n int) (*engine.Solver, *TimeTableGHS, *TimeTableDisjunctive) {
	s := engine.NewSolver()
	starts := make([]engine.IntVar, n)
	tasks := make([]Task, n)
	for i := range n {
		lb := int32(i * 4)
		ub := lb + 2
		if i%3 == 0 {
			ub = lb + 1
		}
		starts[i] = s.NewIntVar(lb, ub)
		tasks[i] = Task{Start: starts[i], Duration: 3, Demand: engine.ConstVar(2)}
	}
	prof := NewProfile(tasks, engine.ConstVar(5))
	return s, NewTimeTableGHSWithProfile(prof), NewTimeTableDisjunctiveWithProfile(prof)
}

func BenchmarkSharedProfileGHSAndTTDR(b *testing.B) {
	for _, n := range []int{30, 120, 300} {
		for _, shared := range []bool{false, true} {
			name := fmt.Sprintf("unshared/n=%d", n)
			if shared {
				name = fmt.Sprintf("shared/n=%d", n)
			}
			b.Run(name, func(b *testing.B) {
				s := engine.NewSolver()
				starts := make([]engine.IntVar, n)
				tasks := make([]Task, n)
				for i := range n {
					lb := int32(i * 4)
					ub := lb + 2
					if i%3 == 0 {
						ub = lb + 1
					}
					starts[i] = s.NewIntVar(lb, ub)
					tasks[i] = Task{Start: starts[i], Duration: 3, Demand: engine.ConstVar(2)}
				}
				var ghs *TimeTableGHS
				var ttdr *TimeTableDisjunctive
				if shared {
					prof := NewProfile(tasks, engine.ConstVar(5))
					ghs = NewTimeTableGHSWithProfile(prof)
					ttdr = NewTimeTableDisjunctiveWithProfile(prof)
				} else {
					ghs = NewTimeTableGHS(tasks, engine.ConstVar(5))
					ttdr = NewTimeTableDisjunctive(tasks, engine.ConstVar(5))
				}
				if err := s.AddPropagator(ttdr); err != nil {
					b.Fatal(err)
				}
				driver := &benchDriverProp{inner: ghs}
				driver.fn = func(ctx *engine.PropagationContext) bool {
					if !ghs.Propagate(ctx) || !ttdr.Propagate(ctx) {
						return false
					}
					b.ReportAllocs()
					b.ResetTimer()
					for range b.N {
						// Invalidate clean trail skip to simulate a new trail wakeup where
						// GHS scans active tasks and TTDR follows on the same trail.
						ghs.cursor.lastTrailLen = -1
						ttdr.cursor.lastTrailLen = -1
						ghs.prof.invalidateClean()
						ttdr.prof.invalidateClean()
						if !ghs.Propagate(ctx) || !ttdr.Propagate(ctx) {
							b.Fatal("unexpected conflict")
						}
					}
					return true
				}
				if err := s.AddPropagator(driver); err != nil {
					b.Fatal(err)
				}
			})
		}
	}
}

func FuzzSharedProfileGHSAndTTDR(f *testing.F) {
	f.Add([]byte{3, 1, 2, 3, 2, 4, 2, 1, 3, 5})
	f.Add([]byte{4, 0, 3, 2, 1, 1, 2, 3, 2, 0, 4, 2, 2, 6})
	f.Fuzz(func(t *testing.T, data []byte) {
		if len(data) < 6 {
			return
		}
		n := 2 + int(data[0]%4)
		varDem := data[1]&1 != 0
		capLB := int32(data[2] % 4)
		capUB := capLB
		if varDem {
			capUB += int32(data[3] % 4)
		} else {
			capUB = int32(1 + data[2]%6)
			capLB = capUB
		}

		idx := 4
		next := func(mod byte) int32 {
			v := data[idx%len(data)] % mod
			idx++
			return int32(v)
		}

		s := engine.NewSolver()
		tasks := make([]Task, n)
		for i := range n {
			slb := next(4)
			sub := slb + next(4)
			dur := next(4)
			sv := s.NewIntVar(slb, sub)
			var dv engine.IntVar
			if varDem {
				dlb := next(3)
				dub := dlb + next(3)
				dv = s.NewIntVar(dlb, dub)
			} else {
				dv = engine.ConstVar(next(4))
			}
			tasks[i] = Task{Start: sv, Duration: dur, Demand: dv}
		}
		capVar := engine.ConstVar(capUB)
		if capLB < capUB {
			capVar = s.NewIntVar(capLB, capUB)
		}

		prof := NewProfile(tasks, capVar)
		ghs := NewTimeTableGHSWithProfile(prof)
		ttdr := NewTimeTableDisjunctiveWithProfile(prof)
		if err := s.AddPropagator(ghs); err != nil {
			t.Fatal(err)
		}
		if err := s.AddPropagator(ttdr); err != nil {
			t.Fatal(err)
		}

		st := s.Solve()
		if st == engine.Satisfiable {
			sol := s.Solution()
			capSol := sol.Value(capVar)
			startsSol := make([]int32, n)
			dursSol := make([]int32, n)
			demsSol := make([]int32, n)
			for i, tk := range tasks {
				startsSol[i] = sol.Value(tk.Start)
				dursSol[i] = tk.Duration
				demsSol[i] = sol.Value(tk.Demand)
			}
			if !checkCumulativeSchedule(startsSol, dursSol, demsSol, capSol) {
				t.Fatalf("invalid solution: cap=%d", capSol)
			}
		}
	})
}

func TestProfileMinHeightClosedAbove(t *testing.T) {
	profile := []profileSeg{
		{start: math.MinInt64, height: 0},
		{start: 2, height: 4},
		{start: 5, height: 2},
		{start: 8, height: 5},
		{start: 10, height: 0},
		{start: math.MaxInt64, height: 0},
	}
	tests := []struct {
		name      string
		segs      []profileSeg
		a, b      int64
		floor     int64
		wantMin   int64
		wantAbove bool
	}{
		{name: "empty profile", segs: nil, a: 2, b: 3, floor: 0, wantMin: 0, wantAbove: false},
		{name: "left out of range", segs: profile, a: 1, b: 4, floor: 0, wantMin: 0, wantAbove: false},
		{name: "right out of range", segs: profile, a: 8, b: 10, floor: 0, wantMin: 0, wantAbove: false},
		{name: "first segment <= floor", segs: profile, a: 2, b: 4, floor: 4, wantMin: 0, wantAbove: false},
		{name: "middle segment <= floor", segs: profile, a: 3, b: 9, floor: 2, wantMin: 0, wantAbove: false},
		{name: "exact floor equality fails", segs: profile, a: 5, b: 7, floor: 2, wantMin: 0, wantAbove: false},
		{name: "strictly above floor across span", segs: profile, a: 2, b: 9, floor: 1, wantMin: 2, wantAbove: true},
		{name: "strictly above floor on single segment", segs: profile, a: 8, b: 9, floor: 4, wantMin: 5, wantAbove: true},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			p := &Profile{segs: tc.segs}
			gotMin, gotAbove := p.minHeightClosedAbove(tc.a, tc.b, tc.floor)
			if gotMin != tc.wantMin || gotAbove != tc.wantAbove {
				t.Fatalf("minHeightClosedAbove(%d, %d, %d) = (%d, %v), want (%d, %v)",
					tc.a, tc.b, tc.floor, gotMin, gotAbove, tc.wantMin, tc.wantAbove)
			}
		})
	}
}
