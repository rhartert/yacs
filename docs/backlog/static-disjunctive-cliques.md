# Root-Level Static Disjunctive Cliques

- **Status:** `idea`

## Summary

At decision level 0 (before search starts), extract **static disjunctive cliques**: sets of at least 3 tasks that can never run simultaneously because every pair violates at least one resource's capacity (`dem_i + dem_j > C`). A clique can draw pairwise conflicts from a single resource (mono-resource) or combine conflicts across multiple resources (multi-resource).

During search, each clique is propagated using an `O(k log k)` Θ-tree disjunctive kernel (detectable precedences and edge-finding, capped at `MaxCliques = 64`). It deliberately skips Not-First / Not-Last (NFNL) filtering, which was slower in practice.

## Rationale / Evidence

Evaluated on the Project Scheduling Problem Library (PSPLIB: `j30`, `j60`, `j120` with 30, 60, and 120 activities; 15-second timeout) against `TimeTableGHS` alone. Scores use **PAR-2** (penalized average runtime, counting each timeout as 2× the time limit; lower is better).

- **`j30` (44 hard instances, all containing at least one static 3-clique):** `36/44` solved, PAR-2 `7,352.2` vs. `8,425.4` (**−12.7%**); geometric mean runtime `0.47×` (`p = 0.0025`); geometric mean conflicts `0.23×` (`p < 0.0001`).
- **`j60 + j120` with at least one static 3-clique (48 instances):** `29/48` solved, PAR-2 `12,392.5` vs. `13,023.3`; total runtime `0.63×`; geometric mean conflicts `0.72×` (`p = 0.0144`).
- **`j60 + j120` with no static 3-clique (78 instances):** zero overhead (`0` watches registered, identical conflict counts).
- **Multi-resource vs. single-resource:** multi-resource extraction outperformed single-resource (`0.61×` geometric mean runtime on `j30`), although across all 2,040 PSPLIB instances none had multi-resource-only cliques without also having a single-resource clique.
- **Why NFNL is disabled:** enabling Not-First / Not-Last was `1.57×` slower on `j30` and `1.27×` slower on `j60 + j120` instances with static cliques.
- **Cheap setup:** root extraction took `22–104 µs` per instance (multi-resource).

## Revisit if

- Ready to open a clean production pull request adding mono- and multi-resource static disjunctive cliques to `propagators/cumulative/`. Also tune `MaxCliques` (`16` vs. `32` vs. `64`) on `j120` (47 of 600 instances hit the cap of 64).
