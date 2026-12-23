# Lean proof for "A Tight Cell-Probe Lower Bound for Dynamic 2D Range Parity"

Young Kun Ko

This repository holds the Lean 4 formalization that accompanies the paper. The paper itself is not included here. Theorem, section and appendix numbers below refer to the paper.

The main theorem of the paper (Theorem 1.1) is the lower bound for dynamic path parity on butterflies, and range parity is Corollary 1.2. The Lean project in `range-parity-lean/` proves Theorems 1.1 and 3.1 and Corollaries 1.2, 1.3 and A.2 (Section 6 of the paper). It proves the range parity results first and obtains Theorem 3.1 from Corollary A.2 by the converse argument in Appendix A.1. For Corollary 1.3(ii) and (iii) it uses a different reduction from the one in Appendix A.3, and these two statements bound the worst-case expected query time without a fixed hard distribution. The step from arbitrary programs to finite decision trees, and the measurability assumptions, are argued in Section 2.2 and are not formalized.

## Reading the Lean proof

The definitions and proofs of all these results are in `range-parity-lean/RangeParityV6.lean`. It imports Lean's standard library and Mathlib. No earlier range parity file or external project theorem is required. Comments inside the file use the numbering of the paper, and `range-parity-lean/statements.md` lists the declarations added for it.

| Declaration | Purpose |
|---|---|
| `Audit.Machine`, `Audit.eval`, `Audit.countReads` | Adaptive operations, total probes and distinct initial reads |
| `RangeParity.Online.Recipe`, `Audit.flatLaw` | Explicit distribution of Section 3 and Appendix A.1 |
| `RangeParity.RankCompression.compressed_dominance` | Lemma A.1, from edge updates to distinct points |
| `Audit.flat_tail` | Corollary A.2, the range parity form of Theorem 3.1, for queries that may abort |
| `Audit.main_from_tail` | Corollary 1.2, deduced at probability 1/2 |
| `ButterflyLB.path_tail` | Theorem 3.1, obtained from Corollary A.2 by the converse in Appendix A.1 |
| `ButterflyLB.path_main` | Theorem 1.1 |
| `StabbingLB.stabbing` | Corollary 1.3(i), rectangle stabbing parity with distinct rectangles |
| `SelectionLB.prefix_selection`, `SelectionLB.prefix_selection_index` | Corollary 1.3(ii), for the parity of the returned index and for the full index |
| `SelectionLB.range_median`, `SelectionLB.range_median_index` | Corollary 1.3(iii), for the parity of the returned index and for the full index |
| `Audit.flat_lower_bound` | Direct proof of the expected range parity bound, used for Corollary 1.3(ii) and (iii) |
| `Audit.nonvacuous` | A correct example machine for range parity |

`StatementChecks.lean`, beside the folder `range-parity-lean/`, proves no new lower bound. It shows that the answer and the rank condition are defined as in the paper, and that the hypotheses can be met.

| Declaration | Purpose |
|---|---|
| `ButterflyLB.answer_eq_labels` | The answer in Theorems 1.1 and 3.1 is the parity of the current labels on the L paths, as in Problem 2 |
| `ButterflyLB.path_main_tight` | The hypotheses of Theorem 1.1 can be met, and its bound is tight |
| `ButterflyLB.path_tail_assumptions`, `Audit.assumptions_met`, `Audit.tail_assumptions_met`, `StabbingLB.assumptions_met`, `SelectionLB.guarantees_met` | The hypotheses of Theorem 3.1 and of Corollaries 1.2, A.2 and 1.3 can be met |
| `SelectionLB.isRank_iff` | The rank condition in Corollary 1.3(ii) and (iii) picks out the kth smallest entry |

## What was checked

On December 23, 2026, Claude compiled `RangeParityV6.lean` (SHA-256 `95fbb6ccea25baa6989302c7f66d9c72b968f7f54aefdcb791e5153ef7dcb78c`) with the Lean 4.24.0 release and Mathlib v4.24.0 built from source, with warnings treated as errors. All 5,831 declarations depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The file contains no `sorry`, `admit` or `native_decide`. A kernel replay with `lean4checker`, which rechecks every proof with Lean's own kernel, passes. nanoda 0.4.33, an independent proof checker that shares no code with Lean's kernel, also accepts every proof in the file and everything it uses from Lean and Mathlib, with only the same three axioms. `CheckAll.lean` and `Correspondence.lean` give the same output as the supplied logs, apart from the platform line. Claude also compared the Lean statements with the numbered statements of the paper, as described in Section 6.

Claude wrote `StatementChecks.lean`. It passes the same checks: it compiles with warnings treated as errors, uses only the three axioms above, and is accepted by `lean4checker` and nanoda.

## Reproducing the check

Use Lean 4.24.0 with Mathlib v4.24.0. The included Lake configuration pins these versions. With Lean and Lake installed through elan, run the following commands in `range-parity-lean/`.

```sh
lake update
lake exe cache get
lake env bash verify.sh
```

If the dependencies are already installed, only the final command is needed. The script builds the proof into a fresh temporary directory with warnings treated as errors. It then checks all declarations, the axiom set and selected dependencies of the final theorems. The final line should read `Stand-alone source and declaration audit passed.`

To check `StatementChecks.lean` as well, run the following commands in `range-parity-lean/`.

```sh
lake build
lake env lean -DwarningAsError=true ../StatementChecks.lean
```

## Checksums

Run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS to verify the included files. The Lean project has its own `SHA256SUMS`, and its files are unchanged from the checked version.
