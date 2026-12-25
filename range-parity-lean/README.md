# Dynamic path parity on butterflies and 2D range parity

This Lean project contains the original proofs in `RangeParityV6.lean` and the bounded-error extension in nine signed modules. `Programs.lean` and `ProgramBounds.lean` extend the results from finite trees to arbitrary programs. It needs only Lean and Mathlib, with no earlier range parity project or compiled project files. The results table below follows the revised manuscript. Comments in the original Lean files, the historical inventory and the original logs retain the December 23 numbering.

## Bounded-error extension

At average success at least 2/3 on the fixed hard law, `Audit.flat_bounded_error`
proves the quadratic expected-query bound under expected amortized updates.
`Audit.flat_third_tail` gives a joint probability greater than 5/96 of a correct
return and more than a constant times (ln n / ln ln n)^2 distinct initial reads.
The butterfly results are `ButterflyLB.path_bounded_error` and
`ButterflyLB.path_bounded_error_real`. See [the proof map](BoundedError.md)
for the precise models and proof dependencies.

Section 5 of the paper enforces the individual allowance and Section 6 proves the signed bound. The paper derives the expectation from the joint event. Lean also retains a direct proof of the expected total probe bound in `SignedEnd.lean`. Appendix B describes the correspondence.

The signed modules have been compiled with warnings treated as errors and audited by Lean's axiom collector. The December 23 verification reports and logs apply to the original files. The original independent nanoda 0.4.33 run covered `RangeParityV6.lean` and the original eight signed modules. The four files added in PR #1 fall outside that run. See the repository README for the scope of each check.

## Reproducing the check

The project pins Lean 4.24.0 and Mathlib v4.24.0. From the extracted project directory, run

```sh
lake update
lake exe cache get
lake env bash verify.sh
```

With dependencies installed, the last command suffices to check V6, all nine signed modules and the two program modules. The supplied `verify.sh` compiles these modules into a fresh temporary directory with warnings treated as errors. It then runs `CheckAll.lean`. The checker rejects project axioms, traverses the dependencies of every declaration in these modules, and permits only `propext`, `Classical.choice` and `Quot.sound`. It also checks selected proof dependencies for ten original results, four bounded-error results and the thirteen results on Corollary 1.3 and arbitrary programs. The original run is recorded in `verification.log`. The extended check ends with `All declarations and proof paths passed.`

## Results

| Updated statement | Lean declaration | Measurement |
|---|---|---|
| Theorem 1.1 | `ButterflyLB.path_bounded_error_real`, `ButterflyLB.path_bounded_error` | Expected probes |
| Corollary 1.2 | `Audit.flat_bounded_error` | Expected probes |
| Theorem 3.1 | `ButterflyLB.path_third_tail` | Joint event for an abortable path query |
| Corollary A.2 | `Audit.flat_third_tail`, `Audit.flat_abort_reads` | Joint event and expected initial reads for an abortable range query |

The supplementary file one directory up, `BoundedErrorChecks.lean`, proves `ButterflyLB.path_third_tail` and `Audit.flat_abort_reads` from `Audit.flat_third_tail`. Run `bash verify-all.sh` at the package root to include these checks and the original statement and correspondence checks.

## Original zero-error results

The two zero-error tail bounds hold for any fixed probability threshold. They remain available as separate results in the original development.

| December 23 manuscript | Lean declaration | What is measured |
|---|---|---|
| Theorem 3.1 | `ButterflyLB.path_tail` | Probability of answering with few distinct initial reads |
| Theorem 1.1, zero error | `ButterflyLB.path_main` | Expected total probes for a path parity query |
| Corollary A.2 | `Audit.flat_tail` | Range parity probability bound |
| Corollary 1.2, zero error | `Audit.main_from_tail` | Expected probes for range parity |
| Corollary 1.3(i) | `StabbingLB.stabbing` | Stabbing parity with distinct rectangles |
| Corollary 1.3(ii) | `SelectionLB.prefix_selection`, `SelectionLB.prefix_selection_index` | Parity of the returned index and the full index for prefix selection |
| Corollary 1.3(iii) | `SelectionLB.range_median`, `SelectionLB.range_median_index` | Parity of the returned index and the full index for lower median |

`statements.md` lists additions to the original range-only file and gives the Lean types. The existing statements and proofs are unchanged.

The optional supplementary checker `Correspondence.lean` prints the definitions and statements used to match the manuscript. It also checks transitive dependencies of ten results. Its output is in `correspondence.log`. To reproduce that check after installing the pinned dependencies, run

```sh
lake env lean -t0 -DwarningAsError=true -o RangeParityV6.olean RangeParityV6.lean
lake env bash -c 'LEAN_PATH="$PWD:$LEAN_PATH" lean -t0 -DwarningAsError=true Correspondence.lean'
```

## From range parity to butterflies

`ButterflyLB.Machine` receives one edge and one XOR bit per update. It receives two full strings at query time. The model has adaptive read and write trees, bounded persistent registers, a random tape, and the integrability hypotheses of the original formalization. The stopped and uninterrupted streams share their update bits. The independent uniform stop lies between rounds N+1 and 2N inclusive.

`ButterflyLB.recover_stream` decodes the first of each four compressed points from its packed first coordinate. The other three points cost no probes. This requires no extra register. To prove `ButterflyLB.ask_injective`, vary one bit in a complete cycle of the largest butterfly. Equality of compressed queries forces agreement on every edge of both paths and hence on the strings. The proofs transfer the answers, distinct initial reads and total probe counts exactly.

The law in `path_tail` is fixed before the requested probability, bit budgets or data structure. The recipe rounds the real update exponent C up, while the hypothesis keeps the original power w^C. The theorem allows aborts, assumes zero error on each supported input, and permits 8NLw^C expected update probes on the full stream. `path_main` specializes to probability 1/2, with budget 2NLw^C, and counts every query probe. `SizeBounds` supplies degree, depth, edge and stream-size bounds.

## Corollary 1.3

The following Lean reductions cover zero error. `SignedCorollaries.lean` applies the same reductions to `Audit.flat_bounded_error` and proves the lower bounds for error at most 1/3 on every input, as in Appendix A of the revised paper.

Stabbing uses the rectangle from each inserted point to (n,n). Injectivity preserves distinctness.

The array proofs use a direct reduction from `Audit.flat_lower_bound` on a smaller grid. This differs from the edge-swap construction in Appendix A. The first coordinates in the hard point stream are distinct, so a single slot per column suffices. The rank proof locates a unique marker whose index reveals dominance parity. Padding turns a prefix rank into a lower median. For both problems the indices are zero-based, intervals are half-open, ranks are one-based, and any index with the appropriate value is allowed in a tie. Values from 0 through n suffice. The query trees may write as well as read.

The array starts at zero. The amortized work guarantee applies to every finite legal update history. `SelectionLB.warm` chooses a fixed history ending at the required initial array with expected excess cost within one unit of its supremum. Appending the encoded writes and then restoring their slots bounds the additional expected work, including initialization in the amortization argument. The history may depend on the data structure and tape distribution. It is fixed before the hard input or the actual tape. This proves the worst-input expected query bound of Corollary 1.3(ii) and (iii).

## Integrity

Run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. The statement inventory also records the hashes of the original and revised proof files.
