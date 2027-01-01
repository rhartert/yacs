# AGENTS.md

Guidance for coding agents working in **YACS (Yet Another CP Solver)** (`github.com/rhartert/yacs`), a CP-native CDCL (LCG) solver in Go with zero external dependencies.

## Repository Layout

| Path | Role |
| :--- | :--- |
| `yacs.go` | Root `yacs` modeling facade combining `engine/` and `propagators/`. |
| `yacs_test.go` | End-to-end solver tests, differential resolver checks, and fuzzing. |
| `engine/` | CP-native CDCL core: predicates, affine integer views, trail and domain assignments, reason store, predicate watching, nogood propagation, conflict analysis, branching, telemetry, and the propagation loop. |
| `propagators/` | Explained CP propagators, with constraint families grouped in subpackages. |
| `examples/` | Standalone runnable examples and benchmark data. |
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
go test -race ./engine ./propagators/...

# Fuzz testing (run per package)
go test -fuzz=Fuzz -fuzztime=5s ./engine
go test -fuzz=Fuzz -fuzztime=5s .
```

## Architecture & Invariants

- **Single CP primitive (`Predicate`)**: Every trail entry, watch key, conflict literal, learned nogood element, and decision is an atomic constraint `[x >= v]`, `[x <= v]`, `[x == v]`, or `[x != v]` packed into an 8-byte `uint64`. Booleans are `[0, 1]` integer domains.
- **No SAT view, no linking clauses**: Domain state lives solely in `Assignments` (hot bounds, monotonic per-variable update histories, and holes) so implicitly entailed (lifted) predicates resolve directly without Boolean encodings or linking clauses.
- **Eager flat reason arena**: `ReasonStore` stores explanations in a flat arena truncated in O(1) on backtrack, using zero-copy references for nogood propagations rather than copying explanation slices.
- **Hole skipping**: Never advance `lb`/`ub` past an interior hole without pushing a trail entry whose reason includes the bound predicate and every skipped hole `[x != h]`.
- **Affine views**: `IntVar` is a zero-allocation `{ID, Scale, Offset}` view. Use floor/ceil integer division for `Scale` translations and flip lower/upper bounds and watches when `Scale < 0`.
- **Extended Nogood Propagation & CPIP**: `NogoodPropagator` runs at highest priority, maintains a generalized 2-distinct-variable watcher invariant, and propagates single-variable nogoods with integer semantics. CPIP stops conflict analysis early only when the single-variable predicate set will actually propagate at the backtrack level.

## Performance & Memory Discipline

- **Protect hot paths**: Propagation, domain updates, predicate watching, conflict analysis, and backtracking dominate runtime — avoid unnecessary heap allocations and extra passes.
- **Reuse scratch storage**: Prefer solver/propagator-owned reusable scratch buffers and O(1)-resettable sets over per-call temporary slice or map allocations inside propagation and analysis loops.
- **Keep hot loops flat and benchmark refactors**: Keep tight inner loops flat when abstractions hurt inlining or register pressure. Verify non-trivial hot-path refactors with before/after microbenchmarks (`ns/op`, `allocs/op`) and an end-to-end equivalence and timing check.
- **Zero external dependencies**: Keep `go.mod` free of external requires.

## Testing & Conventions

- Keep all code `gofmt`-formatted and passing `golangci-lint run ./...` with zero warnings.
- **Evidence-gated heuristics & self-contained backlog notes**: Do not bundle unbenchmarked optional heuristics or tuning knobs into PRs. Record postponed or rejected ideas as standalone files in `docs/backlog/` that are self-contained without prior conversation context.
- **Format-free library packages**: Do not print to stdout/stderr inside library packages (`yacs`, `engine/`, `propagators/`); emit structured telemetry via solver events.
- Pair unit tests 1:1 with source files (`foo.go` ↔ `foo_test.go`). Validate returned solutions directly against raw problem constraints, not just expected counts or optima.
- Check `docs/backlog/README.md` before proposing new propagators or optimizations so postponed/rejected ideas are not re-explored without new evidence.
- Never commit profiling outputs or temporary scratch files.
