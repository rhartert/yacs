# Small-Tuple Cumulative Rules (`ChainGap`, `MPack`, `DFF-Energy`, `PairTTDisj`, `CapGap`)

- **Status:** `rejected`

## Summary

Five localized cumulative and precedence rule prototypes evaluated on the Project Scheduling Problem Library (PSPLIB: `j30`, `j60`, `j120` with 30, 60, and 120 activities) on top of `TimeTableGHS` + root-level multi-resource static disjunctive cliques (without Not-First / Not-Last).

- **`ChainGap`:** Given a precedence chain `u →+ w` and a side task `j` incompatible with both `u` and `w` (`j ⊥ u`, `j ⊥ w`), checks whether `j` can fit between `u` and `w` and tightens `u`'s upper bound or `w`'s lower bound when it cannot.
- **`MPack` (`m = 2, 3`):** Generalizes pairwise disjunctive packing to `m + 1`-task covers where any `m + 1` tasks cannot all overlap simultaneously (their smallest `m + 1` demands exceed capacity `C`), forcing total duration lower bounds over a time window.
- **`DFF-Energy`:** Applies Dual-Feasible Functions (rounding/scaling transformations `f_0^k`, `u^(k)` that preserve knapsack feasibility) to task demands before running cumulative energy overload checks.
- **`PairTTDisj`:** Checks static pairwise demand incompatibility (`dem_i + dem_j > C`) against single-tick mandatory timetable heights without looking a second hop ahead.
- **`CapGap`:** Checks for discrete subset-sum capacity gaps where no combination of available task demands can reach full capacity `C` (reducing effective capacity).

## Rationale / Evidence

In Lazy Clause Generation (LCG) with Conflict-Driven Clause Learning (CDCL), short deductions derivable from timetable propagation are already learned cheaply in 1–2 conflicts.

| Rule | Measured result vs. `TimeTableGHS` + static multi-resource cliques | Why rejected |
| :--- | :--- | :--- |
| `ChainGap` (minimal chains, backoff capped at 8) | `j30` (15s): `33/44` solved vs. `36/44`; `j60+j120` with static cliques (15s): flat PAR-2 (`12,492` vs. `12,441`) | Very sparse on clique-free instances (`j30: 15/195`, `j60: 3/285`, `j120: 0/348`); middle-task and conflict branches are redundant with pairwise checks + `LinearLE` |
| `MPack` (`m = 2, 3`) | Geometric mean conflicts `1.00×` everywhere; `1.66×–4.60×` slower | Small covers are either absent or learned cheaply by CDCL |
| `DFF-Energy` | Geometric mean conflicts `1.00×` everywhere; `5.8×–23.8×` slower | Energy ratios stayed below `0.90` even on the hardest single-resource shaving witnesses |
| `PairTTDisj` | Neutral | Short pairwise timetable exclusions are learned cheaply by CDCL in 1–2 conflicts |
| `CapGap` | `0 / 70` triggers on sampled instances | Never fired |

A follow-up shaving study confirmed that localized small-tuple rules are largely exhausted on PSPLIB: all pairwise and small-tuple rules combined caught **zero** hard gaps (gaps requiring `>= 50` conflicts for `TimeTableGHS` + static cliques to refute from scratch).

## Revisit if

- Targeting non-RCPSP cumulative benchmarks with high-arity subset-sum packing (`m >= 2` covers) or long cross-resource precedence chains where clique-free sparsity does not apply.
