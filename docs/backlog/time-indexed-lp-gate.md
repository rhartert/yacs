# Time-Indexed LP Feasibility Gate (Farkas Cuts)

- **Status:** `idea`

## Summary

A **time-indexed Linear Programming (LP) relaxation** introduces a continuous variable `x_{i,s} ∈ [0, 1]` representing the fraction of task `i` that starts at tick `s`, subject to:
- each task starts once (`Σ_s x_{i,s} = 1`),
- total demand at each resource/tick stays within capacity (`C_r`), and
- precedence constraints hold between tasks.

If that LP is infeasible, its dual certificate (a **Farkas ray**) assigns non-uniform "congestion prices" to ticks and resources and turns directly into a lifted nogood (**Farkas cut**) for Conflict-Driven Clause Learning (CDCL).

Before implementing any simplex solver in zero-dependency Go, run a standalone feasibility check testing whether this LP actually proves the hardest scheduling bottlenecks infeasible.

## Rationale / Evidence

- **Hard-gap shaving** finds bounds that standard propagation misses by refuting candidate bounds (`start_i <= lb` or `start_i >= ub`) with a full solver and measuring how many conflicts a fresh solver needs to prove the same refutation.
- Across 30 hard Project Scheduling Problem Library (PSPLIB) instances (58 high-conflict snapshots yielding 1,015 missed bounds/conflicts), **38 of 39 (`97.4%`) hard gaps** (requiring `>= 50` conflicts to refute from scratch with `TimeTableGHS` + static cliques) were missed by *all* tested propagators combined: `TimeTableGHS`, Time-Table Edge-Finding (TTEF), Time-Table Disjunctive Reasoning (TTDR), Energetic Reasoning (ER), Not-First/Not-Last, fork/join cliques, `PairTTTwoHop`, and `ChainGap`.
- Inspecting the hardest single-resource witnesses (`j3013_5`, `j6046_5`, `j6013_1`, `j12057_1`, `12–27` tasks) showed that TTEF, ER, exact per-tick subset-sum energetic reasoning (MtER), and Dual-Feasible Functions (DFFs) all stayed at `0.82–0.91` utilization — no single flat interval overloads.
- Those bottlenecks are **global non-preemptive discrete packing cores** where infeasibility spans multiple peaks, resources, and precedences simultaneously.

## Revisit if

- Run the standalone time-indexed LP feasibility test on the hardest shaving witnesses:
  - **If the LP is infeasible:** invest in a lightweight dual/Lagrangian Farkas-cut propagator producing lifted nogoods.
  - **If the LP is also feasible:** the cores are irreducibly discrete; focus on search and branching (`SetTimes`, Conflict Ordering Search, restarts, Large Neighborhood Search) rather than heavier propagators.
