# Two-Hop Timetable Push Cascade (`PairTTTwoHop`)

- **Status:** `idea`

## Summary

A **2-hop timetable push cascade** looks one step past a normal timetable deduction without modifying the solver trail. Suppose task `j` cannot start at its earliest start time (`est_j`) because a mandatory-part peak `B1` pushes it forward — and the earliest spot past `B1` immediately collides with a second mandatory-part peak (or a competing unfixed task's forced window) `B2`.

`PairTTTwoHop` computes the combined jump past both obstacles in a single step, emits one compact lifted explanation using a minimal joint cover (`|B1 ∪ B2| <= 3`), and caches fruitless/unchanged profiles so repeated wakeups cost almost nothing. It uses two search guards to avoid slowing down easy instances:
- **Warmup (`WarmupWakes = 64`):** stays dormant for the first 64 propagator wakeups.
- **Exponential backoff (capped at `8`):** skips calls after unproductive wakes, doubling the skip interval up to 8.

## Rationale / Evidence

Evaluated on the Project Scheduling Problem Library (PSPLIB: `j30`, `j60`, `j120` with 30, 60, and 120 activities) on top of `TimeTableGHS` + root-level multi-resource static disjunctive cliques (without Not-First / Not-Last). Scores use **PAR-2** (penalized average runtime counting timeouts at 2× the limit; lower is better).

- **Easy-instance overhead eliminated:** adding warmup + exponential backoff dropped geometric mean runtime on easy instances from `1.98×` down to `1.01×` (`p = 0.1583`).
- **Instances with no static disjunctive 3-clique** (no three tasks pairwise violate `dem_i + dem_j > C`; this is where static cliques do nothing):
  - `j60` (60 instances, 5-second timeout): `56/60` solved, PAR-2 `891.7` vs. `1,076.4` (**−17.2%**); geometric mean conflicts `0.97×` (`p = 0.0313`).
  - `j60 + j120` (78 instances, 15-second timeout): `63/78` solved, PAR-2 `5,957.3` vs. `6,057.3`; total runtime `0.65×`; total conflicts `0.69×`; geometric mean conflicts `0.93×` (`p = 0.0185`).
- **Caveat:** on `15s` runs outside the clique-free subset, standalone solved counts dipped slightly on `j30` (`33/44` vs. `36/44`) and on `j60 + j120` instances with static cliques (`28/48` vs. `29/48`).

## Revisit if

- Run a 60-second multi-seed confirmation focused on clique-free instances (opt-in or enabled only when no static 3-cliques exist) before deciding whether to add it to `propagators/cumulative/`.
