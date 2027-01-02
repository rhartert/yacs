# Forward-Delta Raised-Run Sweep Gating for `TimeTableGHS`

- **Status:** `idea`

## Summary

After a small forward mandatory-part (MP) delta merge in `TimeTableGHS` (where at most four tasks gained or extended an MP since the previous profile snapshot), `filterLowerBounds` and `filterUpperBounds` normally still scan every unfixed task. **Forward-delta raised-run sweep gating** tracks contiguous strictly-raised profile segments during the delta merge (`raisedRuns`, up to 16 runs with overflow fallback) along with their global span (`[deltaMin, deltaMax)`) and peak raised height (`maxRaisedHeight`). On the subsequent sweep—only when no variable is shared across start, demand, or capacity and the previous filter pass completed cleanly—it:

- Splits `mergeDeltaEvents` into three phases (unchanged prefix, active delta window, unchanged suffix).
- Skips any non-dirty task whose forbidden interval cannot overlap a raised run above `ubCap - demand` (using a generation-stamped `dirtyStamp` to mark tasks whose own bounds or MPs changed).
- Jumps straight to the first/last segment of the overlapping raised run and breaks early once tasks pass both the delta window and the furthest dirty task.

The optimization is a strict behavioral no-op: it preserves exact propagation results and `byEST`/`byLCT` sweep order, at a cost of **`+462 / -70` lines of code (LOC)** in `propagators/cumulative/ttghs.go` (**`+392` net LOC**) plus **`+260` test lines** in `propagators/cumulative/ttghs_test.go`.

## Rationale / Evidence

Measured in a controlled 8-variant ablation on top of `main` (`d18be42`) using exact work-signature parity (bit-for-bit identical status, objective, conflicts, decisions, propagations, restarts, learned nogoods, database-reduction events, and solution counts across all 40 end-to-end runs and all 40 oracle cases; zero heap-allocation difference in end-to-end or microbenchmarks):

- **End-to-end suite (28 cases, 5 rotated/interleaved rounds per variant, ~9.2–9.4 s per pass on Apple M1 Pro):**
  - **19** Resource-Constrained Project Scheduling Problem (RCPSP) instances from the Project Scheduling Problem Library (PSPLIB): `6` `j30` (30 activities; 2 exact-optimum, 4 conflict-budgeted 10k–15k), `5` `j60` (60 activities; 10k–12k, including 1 First Unique Implication Point (`1UIP`) run), and `8` `j120` (120 activities; 1 exact-optimum, 7 budgeted 10k–12k, including 1 `1UIP` run).
  - **9** variable-demand / variable-capacity (`vardem_varcap`) cumulative cases (8k conflict budget each): `6` synthetic layered directed acyclic graph (DAG) models (covering constant and variable capacity, `Minimize(capacity)`, `2×`-scaled demands, `n = 30..90`, and 1 `1UIP` run) plus `3` RCPSP-derived models (`j3013_1`, `j609_1`, `j1201_1`) with elastic resource-0 demands and a minimum total-demand constraint so mandatory-part demand upper-bound (UB) filtering runs actively.
  - All runs used Constraint Propagation Implication Point (`CPIP`) analysis (except the 3 explicit `1UIP` cases), restarts enabled, and `alternating(smallest-min, vsids)` branching where Variable State Independent Decaying Sum (VSIDS) alternates with smallest minimum start time.
- **Microbenchmark suite (`BenchmarkTimeTableGHS*`, 6 rotated/interleaved rounds, `-benchmem`, `-benchtime=500ms`):** `12` non-trivial sub-benchmarks (`FullRebuild`, `Incremental1MP`, `MostlyFixed`, and `UnchangedProfileNewTrail` at `n = 30, 120, 500`), excluding the `~3.2 ns/op` `UnchangedProfile` self-wakeup fast exit.

### Marginal effect of raised-run gating (on top of 64-byte `taskState`, sort-skip epochs, and lazy `scp`)

Comparing the full variant against the identical build without raised-run gating (`+462 / -70` LOC in `ttghs.go`, `+260` test lines; negative percentages are faster; intervals are paired 10,000-resample bootstrap 95% confidence intervals (CIs); `p` is two-sided Wilcoxon signed-rank):

| Metric | Paired geomean vs. no-gating | Wins / losses | `p` |
| :--- | :--- | :--- | :--- |
| End-to-end 28 cases (per-case median, 5 rounds) | **`−4.32%`** `[−7.02%, −1.98%]` (`1.045×`) | `22 / 6` | `0.0014` |
| End-to-end 28 cases (min floor, 5 rounds) | **`−1.80%`** `[−3.03%, −0.77%]` (`1.018×`) | `22 / 6` | `0.017` |
| — `rcpsp_j30` (min floor, 6 cases) | `+0.21%` `[−2.11%, +1.64%]` (`0.998×`) | `1 / 5` | `0.0625` |
| — `rcpsp_j60` (min floor, 5 cases) | **`−1.35%`** `[−2.02%, −0.64%]` (`1.014×`) | `5 / 0` | `0.0625` |
| — `rcpsp_j120` (min floor, 8 cases) | **`−3.71%`** `[−7.04%, −1.01%]` (`1.039×`) | `7 / 1` | `0.1094` |
| — `vardem_varcap` (min floor, 9 cases) | **`−1.66%`** `[−2.48%, −0.96%]` (`1.017×`) | `9 / 0` | `0.0039` |
| Micro 12 non-trivial (median, 6 rounds) | **`−16.83%`** `[−26.87%, −7.36%]` (`1.202×`) | `9 / 3` | `0.0161` |
| Micro 12 non-trivial (min floor, 6 rounds) | **`−9.82%`** `[−19.96%, −0.48%]` (`1.109×`) | `7 / 5` | `0.3013` |
| — `FullRebuild/n=500` (min floor) | **`−44.2%`** (`64,196 → 35,812 ns/op`) | — | — |
| — `UnchangedProfileNewTrail/n=500` (min floor) | **`+9.0%`** (`7,861 → 8,567 ns/op`) | — | — |

Standalone on `main` (without the other three changes), raised-run gating measured **`−2.17%`** `[−3.05%, −1.38%]` (`24 / 4`, `p = 9.4e-5`) at the end-to-end min floor (`+0.18%`, `p = 0.99` on noisy medians) and `−6.38%` (`6 / 6`, `p = 0.34`) on the micro min floor. End-to-end memory and garbage collection (GC) were unchanged (`260.0–260.6 MB`, `518k–519k` mallocs, `79–80` GC cycles); microbenchmark allocations were identical to `main` (`0 B/0` on `UnchangedProfile`, `320 B/4` on `FullRebuild`, `272 B/5` on the remaining three benchmarks).

- **Host-load noise caveat:** External macOS load spiked during end-to-end rounds 2–3 (`load_start`: `5.69, 7.20, 13.13, 13.18, 7.55`, producing a `16.185 s` outlier on one full-variant pass), and the 6 microbenchmark rounds (`load_start`: `3.79–7.37`) showed bimodal `~1.3×–2.0×` spikes consistent with Apple Silicon performance-core (P-core) vs. efficiency-core (E-core) or background contention. Both rotated medians and per-case/per-benchmark minimum floors (`min`) are reported above for transparency; the `min` floor aligns tightly across variants (e.g., `c1_c2` vs. `c4_no_raisedruns` matched within `0.1–1.1%` across microbenchmarks).
- **Why deferred:** Although the speedup is real on medium/large schedules (`j60`, `j120`, `vardem_varcap`, and `FullRebuild`), it adds `~392` net LOC (`+260` test lines), a dual merge loop, shared-variable guards, and slight overhead on small/unchanged passes (`j30` `+0.21%`, `UnchangedProfileNewTrail/n=500` `+9.0%`). Landing the 64-byte `taskState` packing first (`+33` net LOC, **`−1.51%`** med / **`−2.00%`** min end-to-end, **`−9.66%`** micro min) keeps `TimeTableGHS` lean ahead of extracting a shared incremental mandatory-part profile across cumulative propagators.
- **Pitfall to avoid when re-implementing:** Do **not** add `p.nextEpoch++; p.lastProfileEpoch = p.nextEpoch` inside `applyForwardDeltasAndPropagate`'s post-merge `if maxHeight > ubCap` branch. That branch runs on variable-demand / variable-capacity models (where `rootDemandChecked == false`, so `mergeDeltaEvents` did not early-abort) after `undoWatermark` has already recorded the delta. Invalidating `profileEpoch` forces a full `buildProfile` rebuild after backtrack instead of rolling back via `undoProfileDeltas`, which reorders `mpTasks` from incremental-append order to `0..n-1`, shifts `filterMandatoryDemands` post order, and caused search-tree drift on `8 / 9` `vardem_varcap` cases (up to `+39.8%` propagations on `syn_vdvc_n90_ms`). Constant-demand / constant-capacity RCPSP suites miss this because `mergeDeltaEvents` always early-aborts first; add variable-demand / variable-capacity cases to any behavioral-noop oracle.
- **Related optimizations from Pull Request (PR) #10 tested and dropped in the same ablation:** Trailed earliest-start-time (`byEST`) / latest-completion-time (`byLCT`) sort-skip epochs (`+184` net LOC standalone, `+193` on top of `taskState`) improved `FullRebuild` microbenchmarks (`−6.77%` micro min standalone) but regressed end-to-end solving (`+1.92%` med / `+0.86%` min standalone; `+4.80%` med / `+0.82%` min on top of `taskState`, helping only `j120` at `−0.79%` min). Lazy synchronization/bypass of the sorted mandatory-part start-endpoint list (`scp`, `+24` net LOC) was essentially flat (`−0.35%` min / `+1.15%` med standalone, `+0.10%` min on top of `taskState` + sort-skip, `+0.69%` micro min).

## Revisit if

- The shared incremental mandatory-part profile extraction across cumulative propagators has stabilized and a clean raised-run consumer fits strictly inside `TimeTableGHS` without duplicating profile-merge logic across propagators.
- Profiling on large-task instances (`n >= 100`, such as `j120` or larger industrial schedules) shows `TimeTableGHS` lower-bound (LB) / UB sweeps after small MP deltas dominating runtime enough to justify `~400` net LOC and a dual merge path—verified on a quiet machine against both constant- and variable-demand/capacity behavioral-noop oracles.
