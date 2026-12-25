# Lean proof for "A Tight Cell-Probe Lower Bound for Dynamic 2D Range Parity"

Young Kun Ko

This repository holds the Lean 4 formalization that accompanies the paper. The paper itself is not included here. Theorem, section and appendix numbers below refer to the paper.

The main theorem of the paper (Theorem 1.1) is a lower bound for dynamic path parity on butterflies, and range parity is Corollary 1.2. Both hold for randomized data structures that answer correctly with probability at least 2/3 on average. The Lean files prove Theorems 1.1 and 3.1 and Corollaries 1.2 and A.2 with this error, and Corollary 1.3 for zero error, as it is stated in the paper. The remark that Corollary 1.3 also holds with error at most 1/3 on every input is proved only in the paper (Appendix A.3).

The Lean proof treats range parity first and obtains the butterfly statements by the converse argument in Appendix A.1. For Corollary 1.3(ii) and (iii) it uses a different reduction from the one in Appendix A.3, and these two statements bound the worst-case expected query time without a fixed hard distribution. The step from arbitrary programs to finite decision trees, and the measurability assumptions, are argued in Section 2.2 and are not formalized.

## Where each result is proved

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 | `ButterflyLB.path_bounded_error_real` | `range-parity-lean/SignedButterfly.lean` |
| Corollary 1.2 | `Audit.flat_bounded_error` | `range-parity-lean/SignedEnd.lean` |
| Corollary 1.3(i) | `StabbingLB.stabbing` | `range-parity-lean/RangeParityV6.lean` |
| Corollary 1.3(ii) | `SelectionLB.prefix_selection`, `SelectionLB.prefix_selection_index` | `range-parity-lean/RangeParityV6.lean` |
| Corollary 1.3(iii) | `SelectionLB.range_median`, `SelectionLB.range_median_index` | `range-parity-lean/RangeParityV6.lean` |
| Theorem 3.1 | `ButterflyLB.path_third_tail` | `BoundedErrorChecks.lean` |
| Corollary A.2 | `Audit.flat_third_tail` | `range-parity-lean/SignedTail.lean` |
| Corollary A.2, last sentence | `Audit.flat_abort_reads` | `BoundedErrorChecks.lean` |

In these files Corollary 1.2, Theorem 3.1 and Corollary A.2 take a whole-number update exponent C. For any other C, round up. `RandomizedStatementChecks.lean` proves them for every real C.

The definitions behind these statements are the following.

| Lean | Meaning |
|---|---|
| `ButterflyLB.Machine`, `Audit.Machine` | A data structure for path parity or range parity, with the random tape fixed |
| `RangeParity.Online.Recipe`, `Audit.flatLaw` | The distribution of Section 3, and the corresponding distribution on points |
| `updates`, `probes`, `initialReads` | The expected number of update probes on the uninterrupted stream, of query probes, and of initial reads (cells whose first access in the query is a read) |
| `successRate`, `lastAccuracy` | The probability of a correct answer, for a query that always answers and for one that may abort |
| `slowCorrect` | The probability that the query answers correctly and has more than u initial reads |

## Files

| File | Contents |
|---|---|
| `range-parity-lean/RangeParityV6.lean` | The machine model, the hard distribution, the simulation lemmas and all zero-error results |
| `range-parity-lean/Signed*.lean` | Eight modules that prove the bounded-error results. `range-parity-lean/BoundedError.md` describes them. |
| `BoundedErrorChecks.lean` | Theorem 3.1 and the last sentence of Corollary A.2 |
| `StatementChecks.lean` | For the zero-error results, shows that the answers are defined as in the paper and that the hypotheses can be met |
| `RandomizedStatementChecks.lean` | Shows that the hypotheses of the bounded-error theorems can be met, and proves equation (1) of Lemma 2.1, Lemmas 5.1, 5.2 and 6.1 and Corollary 5.3 in the form printed in the paper. For Corollary 5.3 it takes the overflow bound of Lemma 4.1 as a hypothesis. |
| `verify-all.sh` | Compiles everything and checks the axioms |

The zero-error versions of Theorems 1.1 and 3.1 and Corollaries 1.2 and A.2 are `ButterflyLB.path_main`, `ButterflyLB.path_tail`, `Audit.main_from_tail` and `Audit.flat_tail`. The proofs of the bounded-error results do not use them, and `range-parity-lean/CheckAll.lean` and `BoundedErrorChecks.lean` check this. Comments in `RangeParityV6.lean`, `StatementChecks.lean` and `statements.md` were written for an earlier draft of the paper, in which the zero-error versions had these numbers.

## What was checked

On December 25, 2026 (UTC), Claude compiled all files with the Lean 4.24.0 release and Mathlib v4.24.0 built from source, with warnings treated as errors, and ran `verify-all.sh` from start to finish. All 6,036 declarations in `range-parity-lean/` depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and so do the theorems in the other three files. No file uses `sorry`, `admit` or `native_decide`.

All proofs also pass two more checkers. `lean4checker` replays them in Lean's own kernel. nanoda 0.4.33 is an independent proof checker that shares no code with Lean's kernel. It accepts every proof in these files and everything they use from Lean and Mathlib, 33,793 declarations in total, with only the same three axioms. Claude also compared the Lean statements with the numbered statements of the paper, as described in Appendix B.

Claude wrote `StatementChecks.lean` and `RandomizedStatementChecks.lean`.

## Reproducing the check

Use Lean 4.24.0 with Mathlib v4.24.0. The included Lake configuration pins these versions. With Lean and Lake installed through elan, run the following commands once to install Mathlib.

```sh
cd range-parity-lean
lake update
lake exe cache get
cd ..
```

Then run

```sh
bash verify-all.sh
```

The script compiles the project into a fresh temporary directory with warnings treated as errors, and checks all declarations, the axioms and selected dependencies of the final theorems. Then it compiles the other three files. The last line should read `All module and supplementary checks passed.`

## Checksums

Run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS to verify the included files. The Lean project has its own `SHA256SUMS`.
