# Dynamic path parity on butterflies and 2D range parity

This stand-alone Lean project follows the numbering of the butterfly manuscript. All project-specific proofs are in `RangeParityV6.lean`. The file imports only the Lean standard library and Mathlib. It needs no earlier range parity project or compiled proof files.

## Reproducing the check

The project pins Lean 4.24.0 and Mathlib v4.24.0. From the extracted project directory, run

```sh
lake update
lake exe cache get
lake env bash verify.sh
```

With dependencies installed, the last command suffices. The supplied `verify.sh` compiles the entire source into a fresh temporary directory with warnings treated as errors. It then runs `CheckAll.lean`. The checker rejects project axioms, traverses the dependencies of every declaration, and permits only `propext`, `Classical.choice` and `Quot.sound`. It also checks selected proof dependencies for all seven new results and the three original range parity results. See `verification.log` for the successful run using the local Mathlib cache. The last line reads `Stand-alone source and declaration audit passed.`

## Results

| Manuscript | Lean declaration | What is measured |
|---|---|---|
| Theorem 3.1 | `ButterflyLB.path_tail` | Probability of answering with few distinct initial reads |
| Theorem 1.1 | `ButterflyLB.path_main` | Expected total probes for a path parity query |
| Corollary A.2 | `Audit.flat_tail` | Range parity probability bound |
| Corollary 1.2 | `Audit.main_from_tail` | Expected probes for range parity |
| Corollary 1.3(i) | `StabbingLB.stabbing` | Stabbing parity with distinct rectangles |
| Corollary 1.3(ii) | `SelectionLB.prefix_selection`, `SelectionLB.prefix_selection_index` | Parity of the returned index and the full index for prefix selection |
| Corollary 1.3(iii) | `SelectionLB.range_median`, `SelectionLB.range_median_index` | Parity of the returned index and the full index for lower median |

`statements.md` lists all additions and gives the Lean types. The existing statements and proofs are unchanged. The inventory compares this proof with the older range-only file in the original manuscript package. The revised manuscript explains the proof paths in Section 6.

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

Stabbing uses the rectangle from each inserted point to (n,n). Injectivity preserves distinctness.

The array proofs use a direct reduction from `Audit.flat_lower_bound` on a smaller grid. This differs from the edge-swap construction in Appendix A.3. The first coordinates in the hard point stream are distinct, so a single slot per column suffices. The rank proof locates a unique marker whose index reveals dominance parity. Padding turns a prefix rank into a lower median. For both problems the indices are zero-based, intervals are half-open, ranks are one-based, and any index with the appropriate value is allowed in a tie. Values from 0 through n suffice. The query trees may write as well as read.

The array starts at zero. The amortized work guarantee applies to every finite legal update history. `SelectionLB.warm` chooses a fixed history ending at the required initial array with expected excess cost within one unit of its supremum. Appending the encoded writes and then restoring their slots bounds the additional expected work, including initialization in the amortization argument. The history may depend on the data structure and tape distribution. It is fixed before the hard input or the actual tape. This proves the worst-input expected query bound of Corollary 1.3(ii) and (iii).

## Integrity

Run `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. The statement inventory also records the hashes of the original and revised proof files.
