# Bounded-error dynamic range parity

This project extends Young Kun Ko's dynamic-range-parity-lean at commit
`413e933cc25dc549a969b8733e24c00b35ca7674`. The original RangeParityV6.lean
is unchanged. Its SHA-256 is
`95fbb6ccea25baa6989302c7f66d9c72b968f7f54aefdcb791e5153ef7dcb78c`.

## Reproduce

Use Lean 4.24.0 and Mathlib v4.24.0. In this directory run

```sh
lake update
lake exe cache get
lake env bash verify.sh
```

The script rebuilds the project modules in a fresh directory with warnings
treated as errors, checks all project declarations and audits the theorem
dependencies. It retains the original V6 checks and adds checks for four
bounded-error endpoints. The permitted axioms are propext, Classical.choice
and Quot.sound. For interactive use, run `lake build` and import SignedEnd,
SignedTail or SignedButterfly.

## Statements

* **Audit.flat_bounded_error** in SignedEnd.lean. For each fixed natural
  exponent C and all sufficiently large n, one V6 hard law works for every
  randomized machine with address, word and persistent register widths at
  most (ln n)^2. Assume expected update probes on the whole m-update list
  at most m w^C and average success at least 2/3 on the stopped query.
  Then expected query probes are at least a positive constant times
  (ln n / ln ln n)^2. The constant may depend on C. The law precedes the
  choice of machine and seed space.
* **Audit.flat_third_tail** in SignedTail.lean. A final query may abort.
  If the unconditional chance of a correct return is at least 2/3, the
  chance of returning the correct bit and reading more than c times
  (ln n / ln ln n)^2 distinct initial words exceeds 5/96. This is a joint
  probability over the law and seed. An abort counts as failure.
* **ButterflyLB.path_bounded_error** and **ButterflyLB.path_bounded_error_real**
  in SignedButterfly.lean transfer the expected bound to path parity using
  V6's reduction. The latter accepts a real update exponent.

All results use V6's finite adaptive trees. A random seed selects a machine
independently of the hard input. The statements assume integrability of the
displayed costs and accuracy statistics. The translation from arbitrary
programs to trees and the associated measurability arguments are in
Programs.lean.

* **SignedCorollaries.lean** proves Corollary 1.3 with bounded error.
  `StabbingLB.stabbing_bounded_error` assumes average success at least 2/3
  on a fixed law. `SelectionLB.prefix_selection_bounded_error` and
  `SelectionLB.range_median_bounded_error` assume error at most 1/3 on every
  legal history and query. The versions with `_index` return the full index.
* **ProgramBounds.lean** states these results for arbitrary programs. The
  translation to finite trees and the measurability are proved in
  Programs.lean.

## Proof map

1. SignedBatch.lean proves a deletion recurrence for signed regular batch
   sums. After an individual paid cap, average correlation 1/4 suffices.
   The row threshold is 1/8 and the regular batch mass bound is (1/16)^(r+1)
   when t r M / |Q| is at most 1/4096.
2. SignedCaps.lean enforces the individual allowance inside the decoder.
   The mask preserves the cancellation weight. Its target is exactly the
   product of individually capped answers.
3. SignedGame.lean keeps the absolute value inside the label average.
   A row test may therefore be used in the analysis without telling the
   decoder which rows passed. Simulation errors are taken under the original
   measure.
4. SignedFinite.lean and SignedCompare.lean instantiate the signed bound
   with V6's records and hard distribution. The dependency checks exclude
   the exact finite comparison and exact range-parity lower bounds.
5. SignedEnd.lean integrates the following per-seed inequality from
   `RangeParity.Online.Params.signedAdvantage` over the machine seed.

       2 hit <= 337/256 + Q/(capQ+1) + U/(4 N W^3)

   Here Q and U are input-averaged query and full-list update probes.
   The epoch payment costs 1/16 and the invalid-history term costs 1/256.
   Expected updates contribute at most another 1/256. Thus accuracy 2/3
   gives expected Q at least (capQ+1)/128, yielding the quadratic exponent.
   This analysis requires no amplification or simultaneous good-seed event.
