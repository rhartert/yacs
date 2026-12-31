# Precedence-Coupled Fork/Join Disjunctive Cliques

- **Status:** `idea`

## Summary

In the Resource-Constrained Project Scheduling Problem (RCPSP), a **fork** is a task `u` that transitively precedes every task in a set `Ω`, and a **join** is a task `w` that transitively succeeds every task in `Ω`. When all tasks in `Ω` (`|Ω| >= 2`) are mutually incompatible by resource demand (even across different resources), they must run sequentially — so `u` must finish early enough, and `w` can start no earlier than the minimum sequential span of `Ω`.

This rule combines transitive precedences with cross-resource disjunctive cliques to tighten anchor tasks `u` and `w` directly, without waiting for individual timetable updates to ripple through the precedence graph.

## Rationale / Evidence

Evaluated on the Project Scheduling Problem Library (PSPLIB: `j30`, `j60`, `j120` with 30, 60, and 120 activities; 10-second timeout) on top of `TimeTableGHS` + root-level multi-resource static disjunctive cliques (without Not-First / Not-Last). Scores use **PAR-2** (penalized average runtime counting timeouts at 2× the limit; lower is better).

- **`j30` (44 hard instances):** `34/44` solved vs. `33/44`; PAR-2 `5,753.3` vs. `6,081.3` (**−5.4%**); geometric mean conflicts `0.82×` (`p = 0.0119`).
- **Instances with no static 3-clique:** zero runtime overhead (no cliques extracted, no watches registered).
- **Current blocker:** root-level extraction took `491–1,723 µs` on `j60` and `j120` instances that have static cliques.
- **Excluded variants:** energy-based and conditional minimum-overlap variants of fork/join were `1.4×–49×` slower when run eagerly and should not be included.

## Revisit if

- Cap or lazily build fork/join clique extraction to bring `j60`/`j120` initialization under `~200 µs`, then evaluate for a production pull request in `propagators/cumulative/`.
