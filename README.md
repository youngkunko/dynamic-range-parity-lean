# Lean proof for "A Tight Cell-Probe Lower Bound for Dynamic 2D Range Parity"

Young Kun Ko

This repository holds the Lean 4 formalization that accompanies the paper. The paper itself is not included here. Theorem, section and appendix numbers below refer to the paper.

The main theorem of the paper (Theorem 1.1) is a lower bound for dynamic path parity on butterflies, and range parity is Corollary 1.2. Both hold for randomized data structures that answer correctly with probability at least 2/3 on average. The Lean files prove Theorems 1.1 and 3.1 and Corollaries 1.2 and A.2 with this error. They prove Corollary 1.3 for zero error, as it is stated in the paper, and also with error at most 1/3 on every input, as in the remark proved in Appendix A.3.

The Lean proof treats range parity first and obtains the butterfly statements by the converse argument in Appendix A.1. For Corollary 1.3(ii) and (iii) it uses a different reduction from the one in Appendix A.3, and these two statements bound the worst-case expected query time without a fixed hard distribution. The bounds are proved for finite decision trees first. `Programs.lean` then proves the step from arbitrary programs to such trees, which Section 2.2 argues informally, and `ProgramBounds.lean` and `ProgramChecks.lean` state all of the results above for arbitrary programs. See [Arbitrary programs](#arbitrary-programs).

## Where each result is proved

| Paper | Lean | File |
|---|---|---|
| Theorem 1.1 | `ButterflyLB.path_bounded_error_real` | `range-parity-lean/SignedButterfly.lean` |
| Corollary 1.2 | `Audit.flat_bounded_error` | `range-parity-lean/SignedEnd.lean` |
| Corollary 1.3(i) | `StabbingLB.stabbing` | `range-parity-lean/RangeParityV6.lean` |
| Corollary 1.3(ii) | `SelectionLB.prefix_selection`, `SelectionLB.prefix_selection_index` | `range-parity-lean/RangeParityV6.lean` |
| Corollary 1.3(iii) | `SelectionLB.range_median`, `SelectionLB.range_median_index` | `range-parity-lean/RangeParityV6.lean` |
| Corollary 1.3(i), error 1/3 | `StabbingLB.stabbing_bounded_error` | `range-parity-lean/SignedCorollaries.lean` |
| Corollary 1.3(ii), error 1/3 | `SelectionLB.prefix_selection_bounded_error`, `SelectionLB.prefix_selection_index_bounded_error` | `range-parity-lean/SignedCorollaries.lean` |
| Corollary 1.3(iii), error 1/3 | `SelectionLB.range_median_bounded_error`, `SelectionLB.range_median_index_bounded_error` | `range-parity-lean/SignedCorollaries.lean` |
| Theorem 3.1 | `ButterflyLB.path_third_tail` | `BoundedErrorChecks.lean` |
| Corollary A.2 | `Audit.flat_third_tail` | `range-parity-lean/SignedTail.lean` |
| Corollary A.2, last sentence | `Audit.flat_abort_reads` | `BoundedErrorChecks.lean` |

In these files Corollary 1.2, Theorem 3.1 and Corollary A.2 take a whole-number update exponent C. For any other C, round up. `RandomizedStatementChecks.lean` proves them for every real C.

## Arbitrary programs

A `CellProbe.Program` fixes its next action (halt, read or write) after every finite sequence of replies. The number of probes is not bounded, a run need not halt, and computation between probes is free. `CellProbe.Process.program_run` shows that an algorithm with any set of internal states is such a program. A run that does not halt has infinite cost, and a query that does not halt counts as an error. Endless local computation without probes is modelled by an answer `none` in the results for queries that may abort.

| Paper | Lean | File |
|---|---|---|
| Section 2.2, one operation | `CellProbe.Program.compile_run` | `range-parity-lean/Programs.lean` |
| Section 2.2, randomized data structures | `CellProbe.transfer`, `CellProbe.transfer_tail` | `range-parity-lean/Programs.lean` |
| Theorem 1.1 | `CellProbe.path_parity` | `range-parity-lean/ProgramBounds.lean` |
| Corollary 1.2 | `CellProbe.range_parity`, `CellProbe.range_parity_every_input` | `range-parity-lean/ProgramBounds.lean` |
| Corollary 1.3(i), error 1/3 | `CellProbe.stabbing`, `CellProbe.stabbing_every_input` | `range-parity-lean/ProgramBounds.lean` |
| Corollary 1.3(ii), error 1/3 | `CellProbe.prefix_selection` | `range-parity-lean/ProgramBounds.lean` |
| Corollary 1.3(iii), error 1/3 | `CellProbe.range_median` | `range-parity-lean/ProgramBounds.lean` |
| Corollary A.2 | `CellProbe.range_parity_tail` | `range-parity-lean/ProgramBounds.lean` |
| Corollary A.2, last sentence | `CellProbe.range_parity_reads` | `ProgramChecks.lean` |
| Corollary A.2, both claims for the same distribution and constant | `CellProbe.range_parity_joint_reads` | `JointA2.lean` |
| Theorem 3.1 | `CellProbe.path_parity_tail` | `ProgramChecks.lean` |

The bounds for expected probe cost assume `CellProbe.Statistics`. For each fixed input the update and query costs and the answer events must be measurable. The tail and initial-read bounds use `CellProbe.TailStatistics`, which also covers events determined by the answer and number of distinct initial reads. The addresses can remain unobserved. When the initial state and each step are random variables, `CellProbe.Randomized.statistics` and `CellProbe.Randomized.tailStatistics` establish these hypotheses. Costs take values in [0, ∞], so finite expected query cost is never an extra hypothesis of these lower bounds.

The proof differs in one detail from Section 2.2. It does not keep only the runs that occur on the hard inputs. For a fixed tape there are finitely many memories, so among the runs of an operation that halt there is a longest one, and the tree is cut off there. This works for all inputs at once, which prefix selection and range median need.

The definitions behind the statements for finite trees are the following.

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
| `range-parity-lean/Signed*.lean` | Nine modules that prove the bounded-error results. `range-parity-lean/BoundedError.md` describes them. |
| `range-parity-lean/Programs.lean` | Arbitrary programs and the step to finite decision trees |
| `range-parity-lean/ProgramBounds.lean` | The bounded-error results for arbitrary programs |
| `BoundedErrorChecks.lean` | Theorem 3.1 and the last sentence of Corollary A.2 |
| `StatementChecks.lean` | For the zero-error results, shows that the answers are defined as in the paper and that the hypotheses can be met |
| `RandomizedStatementChecks.lean` | Shows that the hypotheses of the bounded-error theorems can be met, and proves equation (1) of Lemma 2.1, Lemmas 5.1, 5.2 and 6.1 and Corollary 5.3 in the form printed in the paper. For Corollary 5.3 it takes the overflow bound of Lemma 4.1 as a hypothesis. |
| `ProgramChecks.lean` | Theorem 3.1 and the last sentence of Corollary A.2 for arbitrary programs. Shows that algorithms with internal states and finite trees are programs, and that the hypotheses for programs can be met. |
| `JointA2.lean` | Both claims of Corollary A.2 for arbitrary programs in one theorem, with the same distribution and the same constant |
| `verify-all.sh` | Compiles everything and checks the axioms |

The zero-error versions of Theorems 1.1 and 3.1 and Corollaries 1.2 and A.2 are `ButterflyLB.path_main`, `ButterflyLB.path_tail`, `Audit.main_from_tail` and `Audit.flat_tail`. The proofs of the bounded-error results do not use them, and `range-parity-lean/CheckAll.lean` and `BoundedErrorChecks.lean` check this. Comments in `RangeParityV6.lean`, `StatementChecks.lean` and `statements.md` were written for an earlier draft of the paper, in which the zero-error versions had these numbers.

## What was checked

On December 25, 2026 (UTC), Claude rebuilt all 16 proof files of commit `637e2d4` from source with the Lean 4.24.0 release and Mathlib v4.24.0, with warnings treated as errors. None of these files has changed since that commit. `JointA2.lean` was added later and is covered separately below. All 6,292 declarations in the 12 proof modules in `range-parity-lean/` depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`, and so do the theorems in the other four files. No file uses `sorry`, `admit` or `native_decide`.

All 16 files, including the four files added in PR #1, also pass two more checkers. `lean4checker` replays the proofs in Lean's own kernel. nanoda is an independent proof checker that shares no code with Lean's kernel. It checked 33,469 declarations from these files and from Lean and Mathlib with no errors, and with only the same three axioms. Claude also compared the bounded-error Lean statements for finite trees with the numbered statements of the paper, as described in Appendix B.

`JointA2.lean` compiles in the same setup with warnings treated as errors, depends only on the same three axioms and passes `lean4checker`. nanoda was not run on it.

Claude wrote `StatementChecks.lean`, `RandomizedStatementChecks.lean`, `SignedCorollaries.lean`, `Programs.lean`, `ProgramBounds.lean` and `ProgramChecks.lean`. The statements in the last four files were written from arXiv version 1 and this repository. An audit report on commit `637e2d4` later compared the Lean statements with the revised text of the paper, `range-parity-revised.tex`. That comparison is a mathematical review and not a Lean check. It found no missing lower-bound argument under the usual measurable randomized cell-probe model.

The report's main qualification concerns measurability. `CellProbe.Statistics` and `CellProbe.TailStatistics` make their assumptions for every update list and every query, including illegal inputs and inputs outside the support of the hard distribution. The report says that Section 2.2 can naturally be read this way. A weaker reading, which assumes only the aggregate probabilities or only measurability on legal inputs, is not established.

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

The script compiles the project into a fresh temporary directory with warnings treated as errors, and checks all declarations, the axioms and selected dependencies of the final theorems. Then it compiles the other five files. The last line should read `All module and supplementary checks passed.`

## Checksums

Run `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS to verify the included files. The Lean project has its own `SHA256SUMS`.
