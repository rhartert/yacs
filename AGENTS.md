# AGENTS.md

Guidance for coding agents working in **YACS (Yet Another CP Solver)** (`github.com/rhartert/yacs`), a CP-native CDCL (LCG) solver in Go with zero external dependencies.

## Repository Layout

| Path | Role |
| :--- | :--- |
| `yacs.go` | Root `yacs` modeling facade combining `engine/` and `propagators/`. |
| `yacs_test.go` | End-to-end tests: N-Queens, Knapsack (exact optima), RCPSP, differential 1UIP vs CPIP tests, and fuzzing. |
| `engine/` | CP-native CDCL core: `Predicate`, affine `IntVar`, `Trail`, `Assignments`, `ReasonStore`, `PredicateTracker`, `NogoodPropagator`, `ResolutionResolver`, `Brancher`s, priority propagation loop, `SearchEvent` telemetry, and `Solver`. |
| `propagators/` | Explained CP propagators: `LinearLE` (with optional guard for half-reification), `ReifiedEQ`, `NotEqual`, `AllDifferent` (forward checking + Hall intervals), and `cumulative/` (`TimeTableGHS`, `TimeTableSweep`). |
| `examples/` | Standalone runnable examples (`nqueens`, `knapsack`, `rcpsp`) and benchmark data. |
| `docs/backlog/` | Tracked solver ideas, postponed work, and rejected experiments with rationale and revisit triggers (see `docs/backlog/README.md`). |

## Build, Lint & Test Commands

```bash
# Build all packages
go build ./...

# Lint & static analysis (configured in .golangci.yml)
golangci-lint run ./...
go vet ./...

# All tests with race detector
go test -race ./...

# Fast unit tests
go test -race ./engine ./propagators

# Fuzz testing
go test -fuzz=Fuzz -fuzztime=5s ./engine
go test -fuzz=Fuzz -fuzztime=5s .
```

## Architecture & Invariants

- **Single CP primitive (`Predicate`)**: Every trail entry, watch key, conflict literal, learned nogood element, and decision is an atomic constraint `[x >= v]`, `[x <= v]`, `[x == v]`, or `[x != v]` packed into an 8-byte `uint64`. Booleans are `[0, 1]` integer domains.
- **No SAT view, no linking clauses**: `Assignments` keeps hot `(lb, ub)` slices plus monotonic per-variable update stacks and hole maps so `UpdateInfo(p)` resolves implicitly-entailed (lifted) predicates via binary search.
- **Eager flat reason arena**: `ReasonStore` appends eager explanation slices into a flat `[]Predicate` arena truncated in O(1) on backtrack, with zero-copy tagged `NogoodReason` (`ReasonRef`) references for standard unit nogood propagations.
- **Hole skipping**: Never advance `lb`/`ub` past an interior hole without pushing a trail entry whose reason includes the bound predicate and every skipped hole `[x != h]`.
- **Affine views**: `IntVar` is a zero-allocation `{ID, Scale, Offset}` view. Use `floorDiv64`/`ceilDiv64` for `Scale` translations and flip `LowerBound` ↔ `UpperBound` watches when `Scale < 0`.
- **Extended Nogood Propagation & CPIP**: `NogoodPropagator` runs at priority `0`, maintains a generalized 2-distinct-variable watcher invariant (or two Unknown watches on wide interior ranges), and propagates single-variable nogoods with integer semantics. CPIP stops conflict analysis early only when the single-variable predicate set will actually propagate at `backtrackLevel`.

## Performance & Memory Discipline

- **Protect hot paths**: Propagation, `Assignments.Post`, `PredicateTracker`, conflict analysis, and backtracking dominate runtime — avoid unnecessary heap allocations and extra passes.
- **Reuse scratch storage**: Prefer solver/propagator-owned reusable scratch buffers and O(1)-resettable `ResetSet`s over per-call temporary slice or map allocations inside propagation and analysis loops.
- **Keep hot loops flat and benchmark refactors**: Keep tight inner loops flat when abstractions hurt inlining or register pressure. Verify non-trivial hot-path refactors with before/after microbenchmarks (`ns/op`, `allocs/op`) and an end-to-end equivalence and timing check.
- **Zero external dependencies**: Keep `go.mod` free of external requires.

## Testing & Conventions

- Keep all code `gofmt`-formatted and passing `golangci-lint run ./...` with zero warnings.
- **Evidence-gated heuristics & self-contained backlog notes**: Do not bundle unbenchmarked optional heuristics or tuning knobs into PRs. Record postponed or rejected ideas as standalone files in `docs/backlog/` that are self-contained without prior conversation context.
- **Format-free library packages**: Do not print to stdout/stderr inside `engine/`, `propagators/`, or root `yacs`; emit structured telemetry via `Options.OnEvent` (`engine.SearchEvent`).
- Pair unit tests 1:1 with source files (`foo.go` ↔ `foo_test.go`). Validate returned solutions directly against raw problem constraints, not just expected counts or optima.
- Check `docs/backlog/README.md` before proposing new propagators or optimizations so postponed/rejected ideas are not re-explored without new evidence.
- Never commit profiling outputs (`cpuprof`, `memprof`) or temporary scratch files.
