# Dynamic Plateau Disjunctive Reasoning

- **Status:** `rejected`

## Summary

A **static disjunctive clique** is a set of tasks that can never overlap by resource demand alone (`dem_i + dem_j > C`, where `C` is the resource capacity). They can be extracted once at the root (decision level 0) and propagated as a pure disjunctive (one-task-at-a-time) constraint.

This experiment generalized disjunctive cliques to mid-search **plateaus**: time windows where mandatory parts from background tasks already occupy height `h > 0`, lowering the remaining capacity to `C - h` so that a subset of unfixed tasks becomes pairwise incompatible (`dem_i + dem_j > C - h`) over that window.

## Rationale / Evidence

- Evaluated across 850 solves on the Project Scheduling Problem Library (PSPLIB: `j30`, `j60`, and `j120` with 30, 60, and 120 activities; 30-second timeout) in YACS's Lazy Clause Generation (LCG) solver, which uses Conflict-Driven Clause Learning (CDCL).
- **Net negative for default-on LCG search:** geometric mean runtime was **1.40× slower** than root-level static disjunctive cliques alone.
- **Inert on clique-free instances:** on instances that contain no static disjunctive 3-clique (41%–72% of PSPLIB depending on benchmark size), dynamic plateau reasoning rarely formed useful cliques either.
- **Where it did help:** in **non-learning** constraint programming (no clause learning), it ran **0.72× faster** (28% speedup). In LCG, it slightly reduced conflicts on the hardest instances that already had static cliques (geometric mean conflicts `0.92×`, `p = 0.0280` vs. root-level static cliques), but profile maintenance and wakeup overhead outweighed those savings overall.

## Revisit if

- YACS adds a non-learning constraint programming mode, or targets scheduling benchmarks with persistent, high-height mid-tree plateaus where CDCL struggles to learn pairwise exclusions.
