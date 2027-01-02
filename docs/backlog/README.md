# Backlog

Lightweight in-repo tracker for YACS solver ideas, postponed features, and rejected experiments. Recording rationale, evidence, and revisit triggers here keeps humans and future contributors from re-exploring dead ends without new data.

## Index

| File | Status | Summary |
| :--- | :--- | :--- |
| [static-disjunctive-cliques.md](static-disjunctive-cliques.md) | `idea` | Root-level single- and multi-resource cliques of pairwise incompatible tasks (skipping Not-First/Not-Last) |
| [prec-fork-join-disjunctive.md](prec-fork-join-disjunctive.md) | `idea` | Disjunctive cliques anchored to a shared predecessor (fork) or shared successor (join) |
| [pair-tt-two-hop.md](pair-tt-two-hop.md) | `idea` | Two-step timetable push cascade guarded by warmup and exponential backoff |
| [time-indexed-lp-gate.md](time-indexed-lp-gate.md) | `idea` | Feasibility test for a time-indexed linear programming relaxation on hard packing cores |
| [ttef-gating-and-backoff.md](ttef-gating-and-backoff.md) | `idea` | Search-time depth gating, backoff, and caching to cut wasted `TimeTableEdgeFinding` sweeps |
| [ttghs-raised-run-gating.md](ttghs-raised-run-gating.md) | `idea` | Forward-delta raised-run sweep gating to skip unaffected tasks in `TimeTableGHS` |
| [tt-interior-hole-pruning.md](tt-interior-hole-pruning.md) | `postponed` | Removing narrow forbidden start-time gaps strictly inside a task's `[est, lst]` window |
| [dynamic-plateau-disjunctive.md](dynamic-plateau-disjunctive.md) | `rejected` | Mid-search disjunctive cliques formed over background mandatory-part plateaus |
| [chaingap-and-mpack.md](chaingap-and-mpack.md) | `rejected` | Five localized cumulative/precedence rules that showed no net gain in search |

## Entry Format

Each file covers one topic and uses four short sections:

- **Status:** `idea` | `postponed` | `rejected` | `done`
- **Summary:** What the feature or experiment is, including a concrete example when helpful.
- **Rationale / Evidence:** Measured results or architectural reasoning behind the current status.
- **Revisit if:** The concrete condition that would justify picking this up or re-testing it.

Every note should be **self-contained**: spell out acronyms on first use and define any benchmark split, rule name, or metric inline so a reader does not need to consult other files or past conversations.
