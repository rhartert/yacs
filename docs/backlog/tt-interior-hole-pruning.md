# `TimeTableGHS` Interior Hole Pruning (`MaxHoleGap`)

- **Status:** `postponed`

## Summary

Each task `i` has an earliest start time (`est_i`), latest start time (`lst_i`), duration (`dur_i`), and resource demand (`dem_i`). A task has a **mandatory part** over `[lst_i, est_i + dur_i)` when `lst_i < est_i + dur_i` (meaning it is guaranteed to run during those ticks regardless of its final start time).

Normally, `TimeTableGHS` only tightens the outer start bounds (`est_i` and `lst_i`). This postponed option would also punch out narrow forbidden start ranges strictly inside `(est_i, lst_i)` as explicit domain holes (`[start_i != s]`) whenever the gap width is at most `MaxHoleGap`.

```text
time:   0  1  2  3  4  5  6  7  8  9  10 11
peak:                  #####          (mandatory load 3 on [5, 7); task i: dur=2, dem=2, capacity=4)
start:  OK OK OK OK  X  X  X OK OK OK OK
                     └──┬──┘
               forbidden interior = [4, 6] (width = 3)
```

With `est_i = 0` and `lst_i = 10`, both outer endpoints remain valid, so bounds-only filtering does nothing. With `MaxHoleGap >= 3`, the propagator removes `4`, `5`, and `6` directly.

## Rationale / Evidence

- **Not benchmarked in search yet:** removed from PR #11 to avoid adding unvalidated options to `TimeTableGHS`.
- **Bounds-consistent propagators ignore interior holes:** in YACS's Resource-Constrained Project Scheduling Problem (RCPSP) models, `LinearLE`, `TimeTableGHS`, Time-Table Edge-Finding (TTEF), Time-Table Disjunctive Reasoning (TTDR), and Energetic Reasoning (ER) only watch bound changes (`WatchBounds`). Removing `start_i != 5` inside `[0, 10]` wakes no other propagator.
- **Outer jumps already handle the gap with a simpler explanation:** the moment a bound reaches `4` or `6`, standard `TimeTableGHS` jumps `4 → 7` in `O(1)` using **one** lifted interval explanation. Pre-posting individual holes forces hole-skipping across `K` separate `[start_i != s]` predicates, adding trail/hole-map overhead and extra conflict-analysis resolution steps.
- **Limited upside:** the only narrow benefit in a bounds-driven Lazy Clause Generation (LCG) solver is skipping previously saved branching values (phase-saving) or occasionally feeding `NogoodPropagator` extended propagation on variables with multiple holes.

## Revisit if

- YACS adds domain-consistent propagators or constraints watching interior value removals (`EventRemoval`), such as `Element`, `Table`, or eager direct encodings where removing a value triggers immediate unit propagation.
- A controlled benchmark on PSPLIB (Project Scheduling Problem Library) measures a clear net win from phase-saving skips or extended nogood propagation.
