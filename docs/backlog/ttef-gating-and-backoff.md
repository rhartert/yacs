# Gating and Backoff for `TimeTableEdgeFinding` (TTEF)

- **Status:** `idea`

## Summary

Keep `TimeTableEdgeFinding` (an `O(n²)` cumulative Time-Table Edge-Finding propagator) as an optional, opt-in propagator for now, and revisit **search-time gating** as follow-up work:
- Skip shallow decision levels (`DL`) and early wakeups where TTEF rarely triggers.
- Apply exponential backoff after unproductive (zero-hit) passes.
- Cache fruitless snapshots so unchanged or unpromising task windows are not re-scanned repeatedly.

The goal is to eliminate the large majority of wasted `O(n²)` sweeps while preserving TTEF's mid- and deep-tree pruning.

## Rationale / Evidence

Benchmarked `TimeTableGHS` alone vs. unconditional `TimeTableGHS + TimeTableEdgeFinding` across all **2,040** Resource-Constrained Project Scheduling Problem (RCPSP) instances in the Project Scheduling Problem Library (PSPLIB: `j30`, `j60`, `j90`, `j120` with 30, 60, 90, and 120 activities; 60-second timeout; `alternating(smallest-min, vsids)` branching where Variable State Independent Decaying Sum (VSIDS) alternates with smallest minimum start time; Constraint Propagation Implication Point (CPIP) conflict analysis and restarts enabled). Scores use **PAR-2** (penalized average runtime, counting each timeout at 2× the limit; lower is better).

- **Unconditional TTEF hurts overall wall-clock time:**
  - Solved: `1,536 / 2,040` vs. `1,546 / 2,040` (`−10`; `0` instances solved only with TTEF vs. `10` solved only with `TimeTableGHS` alone).
  - PAR-2: `30,047.8 ms` vs. `29,519.7 ms` (`+1.79%` worse).
  - Common-solved geometric mean runtime: `3.20×` slower (`15` wins / `609` losses, `p = 0.0000`).
  - Solver throughput (conflicts per second) roughly halved: `0.534×` overall (`0.487×` on `j120`).
  - On the 494 instances where both timed out, TTEF executed `0.559×` as many conflicts and ended with worse incumbent makespans (`+0.251` average delta; `87` wins / `239` ties / `168` losses).
- **Easy solves pay overhead for zero gain:** on the `1,279` common-solved instances taking fewer than 100 conflicts with `TimeTableGHS`, `92.3%` (`1,181 / 1,279`) had identical conflict counts.
- **Hard solves show real pruning:** on the `127` common-solved instances taking at least 1,000 conflicts with `TimeTableGHS`, TTEF reduced geometric mean conflicts to **`0.873×`** (`−12.7%`, `74` wins / `53` losses, `13` instances cut by `>= 2×` — up to `20×` on `j12028_6` and `10.7×` on `j9026_2`) and decisions/propagations by `~9–10%`, while `ms/propagation` rose **`2.30×`**.
- **Filtering happens mid-to-deep in the tree, not at the root:**
  - Root scan (`DL = 0`) across all 2,040 instances: **`0 / 2,040`** hits at initial horizon and only **`17 / 2,040` (`0.8%`)** at tight makespan (`0` root conflicts).
  - Search trace across 20 hard instances (`5s` each): TTEF consumed **`51.1%` of total solve time** (up to `87.4%` on `j12028_6` and `84.4%` on `j1208_1`), and **`94.1%` of TTEF's runtime was spent on zero-hit calls**.
  - Hit rate climbed steadily with decision level:

| Decision level | Share of calls | Share of hits | Hit rate | Share of TTEF time |
| :--- | ---: | ---: | ---: | ---: |
| `DL = 0` (init + post-incumbent) | `0.1%` | `0.0%` | `0.00%` | `0.4%` |
| `DL = 1..5` | `7.1%` | `3.1%` | `2.43%` | `8.4%` |
| `DL = 6..15` | `46.6%` | `37.8%` | `4.56%` | `41.8%` |
| `DL = 16..30` | `16.4%` | `11.8%` | `4.04%` | `16.4%` |
| `DL = 31..60` | `25.0%` | `38.2%` | `8.58%` | `27.5%` |
| `DL > 60` | `4.8%` | `9.2%` | `10.78%` | `5.5%` |

## Revisit if

- Evaluate a gated/throttled variant (warmup or minimum depth, exponential backoff after fruitless passes, and cheap fruitless-snapshot caching) on PSPLIB to see whether cutting most of the `94.1%` wasted scan time turns TTEF into a net wall-clock win on hard instances.
