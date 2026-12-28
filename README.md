# YACS — Yet Another CP Solver

**YACS** is a **CP-native CDCL (Lazy Clause Generation)** constraint programming solver written in pure Go with **zero external dependencies**.

## Architecture

YACS reasons directly over integer domains using atomic predicates—no SAT variable encoding and no linking clauses:

- **Single 8-byte `Predicate` primitive**: Every trail entry, watch key, explanation literal, learned nogood element, and search decision is an atomic constraint (`[x >= v]`, `[x <= v]`, `[x == v]`, `[x != v]`) packed into a `uint64`. Booleans are `[0, 1]` integer domains.
- **Zero-allocation affine views (`IntVar`)**: `Scale*x + Offset` views (`OffsetBy`, `ScaleBy`, `Negate`) let models express shifted/scaled terms—such as N-Queens diagonals or negated linear terms—without introducing auxiliary domains.
- **Lifted domain state & eager reason arena**: `Assignments` pairs hot `(lb, ub)` slices with monotonic update stacks and hole maps so `UpdateInfo` resolves lifted predicates in $O(\log n)$. `ReasonStore` stores eager explanation slices in a flat arena truncated in $O(1)$ on backtrack.
- **Extended Nogood Propagation & CPIP**: `NogoodPropagator` runs at priority `0` with a 2-distinct-variable watcher invariant and single-variable integer semantics. Conflict analysis supports both 1UIP and Conflict-Driven Predicate Inference Propagation (CPIP), plus assumption-based UNSAT core extraction, restarts, and LBD-based database reduction.
- **Explained global CP propagators**:
  - `LinearLE` (with optional guard for half-reification) and slack-lifted explanations
  - `ReifiedLE`, `ReifiedEQ`, `BoolAnd`, `BoolOr`
  - `NotEqual` and `AllDifferent` (cascading forward checking + $O(n \log n)$ Lopez-Ortiz Hall-interval bounds consistency with lifted explanations)
  - `cumulative.TimeTableGHS` (incremental Gay-Hartert-Schaus mandatory-part cumulative propagator with delta-merge, shallow undo, monotone sweeps, and O(1) lifted interval explanations) and `cumulative.TimeTableSweep` (stateless sweep-line cumulative baseline)

## Repository Layout

| Path | Role |
| :--- | :--- |
| `yacs.go` | Root `yacs` modeling facade re-exporting core types, branchers, and `Solver`. |
| `yacs_test.go` | End-to-end tests (N-Queens, Knapsack, RCPSP, 1UIP vs CPIP, assumptions, telemetry) and `FuzzYACS`. |
| `engine/` | CP-native CDCL core (`Predicate`, `IntVar`, `Trail`, `Assignments`, `ReasonStore`, `PredicateTracker`, `NogoodPropagator`, `ResolutionResolver`, `Brancher`s, `Solver`). |
| `propagators/` | Explained CP propagators (`LinearLE`, `ReifiedEQ`, `NotEqual`, `AllDifferent`) and `propagators/cumulative/` (`TimeTableGHS`, `TimeTableSweep`). |
| `examples/` | Runnable CLI examples (`nqueens`, `knapsack`, `rcpsp`) and benchmark instances. |

## Quick Usage

```go
package main

import (
	"fmt"

	"github.com/rhartert/yacs"
)

func main() {
	s := yacs.NewSolver()

	const n = 8
	queens := make([]yacs.IntVar, n)
	diagUp := make([]yacs.IntVar, n)
	diagDown := make([]yacs.IntVar, n)
	for i := range n {
		queens[i] = s.NewIntVar(0, n-1)
		diagUp[i] = queens[i].OffsetBy(int32(i))
		diagDown[i] = queens[i].OffsetBy(-int32(i))
	}

	_ = s.AddAllDiff(queens)
	_ = s.AddAllDiff(diagUp)
	_ = s.AddAllDiff(diagDown)

	if s.Solve() == yacs.Satisfiable {
		sol := s.Solution()
		for i, q := range queens {
			fmt.Printf("row %d -> col %d\n", i, sol.Value(q))
		}
	}
}
```

## Build, Lint & Test

```bash
# Build all packages
go build ./...

# Static analysis & lint
go vet ./...
golangci-lint run ./...

# Run all tests with race detector
go test -race -v ./...

# Fuzz testing
go test -fuzz=Fuzz -fuzztime=5s ./engine
go test -fuzz=Fuzz -fuzztime=5s .

# Run CLI examples
go run ./examples/nqueens -n 8 -all
go run ./examples/knapsack examples/knapsack/instances_01_KP/low-dimensional/f1_l-d_kp_10_269
go run ./examples/rcpsp examples/rcpsp/data/test/test_a.json
```
