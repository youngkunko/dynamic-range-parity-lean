# Statement inventory for dynamic path parity on butterflies

## Bounded-error extension

The eight Signed modules add four endpoints documented in
[BoundedError.md](BoundedError.md). The inventory and file comparisons
below describe the original December 23 release.

## Original release

No pre-existing Lean statement or proof changed. All original declarations, including the entire `Audit` namespace, agree with the supplied source after the four comment edits. No declaration was removed.

The new material includes 91 theorems (64 public and 27 private), 70 definitions, 2 abbreviations and 6 structures. The list below covers every explicitly written declaration. Lean also generates auxiliary declarations such as recursors and equation lemmas. The module audit checks those as well.

## Changes outside the new declarations

- The file heading and entry-point guide now use the butterfly manuscript’s numbering.
- The docstrings for `Audit.flat_tail`, `Audit.main_from_tail` and `Audit.flat_lower_bound` identify Corollaries A.2, 1.2 and 1.2 respectively.
- `CheckAll.lean` retains every original test and adds dependency checks and `#check` commands for the seven new results. It adds no named mathematical statement.
- `verify.sh`, `lean-toolchain` and `lakefile.toml` are byte-identical to the supplied files.

## Manuscript correspondence

| Manuscript | Declaration | Result | Source line |
|---|---|---|---:|
| Theorem 3.1 | `ButterflyLB.path_tail` | Abortable query, distinct initial reads, update budget 8NLw^C | 24034 |
| Theorem 1.1 | `ButterflyLB.path_main` | Expected query probes, update budget 2NLw^C | 24114 |
| Corollary 1.3(i) | `StabbingLB.stabbing` | Stabbing parity with distinct rectangles | 24355 |
| Corollary 1.3(ii) | `SelectionLB.prefix_selection` | Prefix selection, index parity | 25299 |
| Corollary 1.3(ii) | `SelectionLB.prefix_selection_index` | Prefix selection, full index | 25388 |
| Corollary 1.3(iii) | `SelectionLB.range_median` | Lower median, index parity | 25303 |
| Corollary 1.3(iii) | `SelectionLB.range_median_index` | Lower median, full index | 25391 |

## Complete register in source order

All line numbers refer to the accompanying `RangeParityV6.lean`. The final section gives the Lean types, including implicit section variables. Private declarations use their source names.

### ButterflyLB (52)

| Line | Kind | Name |
|---:|---|---|
| 23450 | def | `ButterflyLB.edges` |
| 23452 | theorem | `ButterflyLB.edge_bound` |
| 23462 | theorem | `ButterflyLB.edges_le` |
| 23477 | def | `ButterflyLB.SizeBounds` |
| 23483 | theorem | `ButterflyLB.recipe_size` |
| 23536 | theorem | `ButterflyLB.size_eventually` |
| 23561 | private theorem | `ButterflyLB.query_of_edges` |
| 23571 | private theorem | `ButterflyLB.query_of_hidden` |
| 23593 | private theorem | `ButterflyLB.largest_cycle_fits` |
| 23604 | theorem | `ButterflyLB.ask_injective` |
| 23668 | def | `ButterflyLB.unpackX` |
| 23671 | private theorem | `ButterflyLB.unpackX_number` |
| 23680 | def | `ButterflyLB.recover` |
| 23688 | private theorem | `ButterflyLB.recover_offset` |
| 23700 | private theorem | `ButterflyLB.recover_four` |
| 23721 | private theorem | `ButterflyLB.recover_last` |
| 23753 | theorem | `ButterflyLB.recover_stream` |
| 23767 | private theorem | `ButterflyLB.pack_x_nodup` |
| 23784 | theorem | `ButterflyLB.x_nodup` |
| 23824 | structure | `ButterflyLB.Machine` |
| 23830 | abbrev | `ButterflyLB.Last` |
| 23833 | def | `ButterflyLB.step` |
| 23837 | def | `ButterflyLB.run` |
| 23840 | def | `ButterflyLB.ask` |
| 23844 | def | `ButterflyLB.finish` |
| 23850 | def | `ButterflyLB.total` |
| 23855 | def | `ButterflyLB.answer` |
| 23858 | theorem | `ButterflyLB.answer_snoc` |
| 23864 | def | `ButterflyLB.full` |
| 23866 | theorem | `ButterflyLB.legal_updates` |
| 23877 | def | `ButterflyLB.updates` |
| 23880 | def | `ButterflyLB.probes` |
| 23886 | def | `ButterflyLB.probability` |
| 23891 | def | `ButterflyLB.decodeQuery` |
| 23894 | theorem | `ButterflyLB.decodeQuery_eq` |
| 23899 | def | `ButterflyLB.simulate` |
| 23908 | def | `ButterflyLB.simulateLast` |
| 23911 | theorem | `ButterflyLB.run_filter` |
| 23923 | def | `ButterflyLB.bitEquiv` |
| 23926 | def | `ButterflyLB.stoppedEquiv` |
| 23929 | theorem | `ButterflyLB.answer_eq` |
| 23949 | def | `ButterflyLB.decode` |
| 23951 | theorem | `ButterflyLB.decode_prefix` |
| 23959 | abbrev | `ButterflyLB.translate` |
| 23961 | theorem | `ButterflyLB.update_eq` |
| 23972 | theorem | `ButterflyLB.stopped_run` |
| 23979 | theorem | `ButterflyLB.reply_eq` |
| 23985 | theorem | `ButterflyLB.probability_eq` |
| 24004 | theorem | `ButterflyLB.probes_eq` |
| 24034 | theorem | `ButterflyLB.path_tail` |
| 24106 | theorem | `ButterflyLB.total_reply` |
| 24114 | theorem | `ButterflyLB.path_main` |

### StabbingLB (26)

| Line | Kind | Name |
|---:|---|---|
| 24196 | structure | `StabbingLB.Rectangle` |
| 24200 | def | `StabbingLB.valid` |
| 24203 | def | `StabbingLB.contains` |
| 24206 | def | `StabbingLB.parity` |
| 24211 | structure | `StabbingLB.Inputs` |
| 24234 | structure | `StabbingLB.Machine` |
| 24242 | def | `StabbingLB.step` |
| 24246 | def | `StabbingLB.run` |
| 24249 | def | `StabbingLB.ask` |
| 24253 | def | `StabbingLB.stopped` |
| 24255 | def | `StabbingLB.updates` |
| 24258 | def | `StabbingLB.probes` |
| 24263 | def | `StabbingLB.fast` |
| 24269 | def | `StabbingLB.corner` |
| 24271 | theorem | `StabbingLB.corner_injective` |
| 24274 | theorem | `StabbingLB.corner_valid` |
| 24278 | theorem | `StabbingLB.parity_map` |
| 24284 | def | `StabbingLB.law` |
| 24309 | theorem | `StabbingLB.stopped_map` |
| 24313 | def | `StabbingLB.reduce` |
| 24319 | theorem | `StabbingLB.run_map` |
| 24324 | theorem | `StabbingLB.ask_map` |
| 24329 | theorem | `StabbingLB.updates_eq` |
| 24335 | theorem | `StabbingLB.probes_eq` |
| 24343 | theorem | `StabbingLB.fast_eq` |
| 24355 | theorem | `StabbingLB.stabbing` |

### SelectionLB (91)

| Line | Kind | Name |
|---:|---|---|
| 24413 | def | `SelectionLB.IsRank` |
| 24418 | def | `SelectionLB.len` |
| 24420 | def | `SelectionLB.offset` |
| 24422 | def | `SelectionLB.pad` |
| 24424 | def | `SelectionLB.base` |
| 24427 | def | `SelectionLB.marker` |
| 24429 | def | `SelectionLB.seed` |
| 24433 | def | `SelectionLB.slot` |
| 24435 | def | `SelectionLB.val` |
| 24437 | def | `SelectionLB.put` |
| 24439 | def | `SelectionLB.arr` |
| 24442 | def | `SelectionLB.block` |
| 24444 | def | `SelectionLB.kth` |
| 24446 | def | `SelectionLB.plen` |
| 24448 | def | `SelectionLB.extra` |
| 24451 | def | `SelectionLB.start` |
| 24453 | def | `SelectionLB.stop` |
| 24455 | def | `SelectionLB.rank` |
| 24457 | def | `SelectionLB.mask` |
| 24460 | private theorem | `SelectionLB.offset_bounds` |
| 24465 | private theorem | `SelectionLB.marker_bound` |
| 24471 | theorem | `SelectionLB.seed_le` |
| 24478 | theorem | `SelectionLB.seed_outside` |
| 24485 | theorem | `SelectionLB.slot_lt` |
| 24493 | theorem | `SelectionLB.val_le` |
| 24497 | theorem | `SelectionLB.seed_zero_slot` |
| 24502 | theorem | `SelectionLB.arr_nil` |
| 24504 | private theorem | `SelectionLB.block_bound` |
| 24510 | private theorem | `SelectionLB.kth_bound` |
| 24517 | private theorem | `SelectionLB.extra_le` |
| 24523 | theorem | `SelectionLB.query_valid` |
| 24534 | def | `SelectionLB.dominated` |
| 24537 | private theorem | `SelectionLB.nodup_slots` |
| 24553 | private theorem | `SelectionLB.fold_other` |
| 24564 | theorem | `SelectionLB.arr_other` |
| 24569 | theorem | `SelectionLB.arr_at` |
| 24581 | private theorem | `SelectionLB.arr_low` |
| 24589 | private theorem | `SelectionLB.hits_bound` |
| 24603 | private theorem | `SelectionLB.marker_block` |
| 24617 | private theorem | `SelectionLB.val_cases` |
| 24633 | private theorem | `SelectionLB.count_slots` |
| 24681 | private theorem | `SelectionLB.marker_mono` |
| 24687 | private theorem | `SelectionLB.prefix_compare` |
| 24702 | private theorem | `SelectionLB.prefix_count` |
| 24728 | private theorem | `SelectionLB.unique_value` |
| 24751 | private theorem | `SelectionLB.forced` |
| 24773 | private theorem | `SelectionLB.xor_mod` |
| 24787 | theorem | `SelectionLB.rank_correct` |
| 24830 | def | `SelectionLB.applyWrites` |
| 24833 | def | `SelectionLB.Legal` |
| 24836 | def | `SelectionLB.encode` |
| 24840 | private theorem | `SelectionLB.write_positions` |
| 24857 | theorem | `SelectionLB.seed_exists` |
| 24872 | theorem | `SelectionLB.writes_eq` |
| 24915 | theorem | `SelectionLB.rescale` |
| 24984 | theorem | `SelectionLB.warm` |
| 25009 | theorem | `SelectionLB.uniform_integral` |
| 25043 | structure | `SelectionLB.Machine` |
| 25049 | def | `SelectionLB.step` |
| 25053 | def | `SelectionLB.run` |
| 25056 | def | `SelectionLB.work` |
| 25058 | def | `SelectionLB.ask` |
| 25064 | def | `SelectionLB.Valid` |
| 25072 | def | `SelectionLB.Guarantee` |
| 25082 | def | `SelectionLB.flip` |
| 25088 | theorem | `SelectionLB.flip_eval` |
| 25095 | def | `SelectionLB.reduce` |
| 25102 | theorem | `SelectionLB.run_snoc` |
| 25107 | theorem | `SelectionLB.reduced_run` |
| 25120 | theorem | `SelectionLB.reduced_ask` |
| 25126 | theorem | `SelectionLB.work_mono` |
| 25137 | theorem | `SelectionLB.reduced_work` |
| 25162 | theorem | `SelectionLB.initial_history` |
| 25200 | theorem | `SelectionLB.bounds` |
| 25258 | theorem | `SelectionLB.columns` |
| 25267 | def | `SelectionLB.LowerBound` |
| 25274 | theorem | `SelectionLB.order_statistics` |
| 25299 | theorem | `SelectionLB.prefix_selection` |
| 25303 | theorem | `SelectionLB.range_median` |
| 25320 | structure | `SelectionLB.IndexMachine` |
| 25326 | def | `SelectionLB.indexBit` |
| 25332 | theorem | `SelectionLB.indexBit_eval` |
| 25340 | def | `SelectionLB.toParity` |
| 25344 | def | `SelectionLB.indexAsk` |
| 25348 | theorem | `SelectionLB.ask_toParity` |
| 25353 | def | `SelectionLB.IndexGuarantee` |
| 25362 | theorem | `SelectionLB.parity_guarantee` |
| 25373 | def | `SelectionLB.IndexLowerBound` |
| 25380 | theorem | `SelectionLB.index_lower_bound` |
| 25388 | theorem | `SelectionLB.prefix_selection_index` |
| 25391 | theorem | `SelectionLB.range_median_index` |

## File identification

- Supplied proof SHA-256 — `f6b55eb7547ba79e503da10e722cadc7ba8a1f5c30412a874ef3c17641a9d297`
- Revised proof SHA-256 — `95fbb6ccea25baa6989302c7f66d9c72b968f7f54aefdcb791e5153ef7dcb78c`

## Lean types

These are Lean’s pretty-printed types. Each type includes the variables and type class arguments inferred by Lean. The structures and the definitions of the lower-bound predicates are expanded in the proof file.

### ButterflyLB.edges

```lean
RangeParity.Online.Params → ℕ
```

### ButterflyLB.edge_bound

```lean
∀ (p : RangeParity.Online.Params), ButterflyLB.edges p ≤ 2 * p.L * p.B ^ (p.L + 1)
```

### ButterflyLB.edges_le

```lean
∀ (p : RangeParity.Online.Params), ButterflyLB.edges p ≤ p.N
```

### ButterflyLB.SizeBounds

```lean
ℕ → ℕ → RangeParity.Online.Params → Prop
```

### ButterflyLB.recipe_size

```lean
∀ {C n : ℕ} {p : RangeParity.Online.Params},
  RangeParity.Online.Recipe C n p → 4 ≤ Real.log ↑n → ButterflyLB.SizeBounds C n p
```

### ButterflyLB.size_eventually

```lean
∀ (C : ℕ),
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∀ (p : RangeParity.Online.Params), RangeParity.Online.Recipe C n p → ButterflyLB.SizeBounds C n p
```

### ButterflyLB.query_of_edges

```lean
∀ {d B : ℕ} {q q' : RangeParity.ExposureDigits.Query d B},
  (∀ (t : Fin d), RangeParity.ExposureDigits.edge le_rfl t q = RangeParity.ExposureDigits.edge le_rfl t q') → q = q'
```

### ButterflyLB.query_of_hidden

```lean
∀ {d B e : ℕ} (edges : RangeParity.ExposureDigits.Edge d B ≃ Fin e)
  {q q' : RangeParity.ExposureDigits.Query d B},
  (∀ (X : Fin e → Bool),
      RangeParity.ExposureDigits.hidden le_rfl edges X q = RangeParity.ExposureDigits.hidden le_rfl edges X q') →
    q = q'
```

### ButterflyLB.largest_cycle_fits

```lean
∀ (p : RangeParity.Online.Params), p.L * p.B ^ p.L * p.B ≤ p.N
```

### ButterflyLB.ask_injective

```lean
∀ (p : RangeParity.Online.Params), Function.Injective p.ask
```

### ButterflyLB.unpackX

```lean
Finset ℕ → ℕ → ℕ
```

### ButterflyLB.unpackX_number

```lean
∀ {S : Finset ℕ} {u : ℕ},
  u ∈ S → ButterflyLB.unpackX S (RangeParity.RankCompression.number S u) = u
```

### ButterflyLB.recover

```lean
ℕ →
  ℕ → List RangeParity.Geometry.Deposit → RangeParity.Geometry.Point → Option RangeParity.Geometry.Deposit
```

### ButterflyLB.recover_offset

```lean
∀ {B L : ℕ} {s : List RangeParity.Geometry.Deposit} {i : ℕ}
  {q : RangeParity.Geometry.Point},
  i < 4 * s.length →
    RangeParity.Geometry.offset (4 * s.length) i q ∈ RangeParity.RankCompression.palette B L (4 * s.length) s →
      ButterflyLB.recover B L s
          (RangeParity.RankCompression.compress B L s (RangeParity.Geometry.offset (4 * s.length) i q)) =
        if i % 4 = 0 then
          Option.map
            (fun e => { depth := e.depth, layer := e.layer, src := e.src, dst := e.dst, bit := decide (q.1 < B ^ L) })
            (RangeParity.RankCompression.paint false s)[i / 4]?
        else none
```

### ButterflyLB.recover_four

```lean
∀ {B L : ℕ} {s : List RangeParity.Geometry.Deposit} {i : ℕ}
  {q₀ q₁ q₂ q₃ : RangeParity.Geometry.Point} {d : RangeParity.Geometry.Deposit},
  i < s.length →
    (RangeParity.RankCompression.paint false s)[i]? =
        some { depth := d.depth, layer := d.layer, src := d.src, dst := d.dst, bit := false } →
      decide (q₀.1 < B ^ L) = d.bit →
        (∀ v ∈ RangeParity.Geometry.pack (4 * s.length) (4 * i) [q₀, q₁, q₂, q₃],
            v ∈ RangeParity.RankCompression.palette B L (4 * s.length) s) →
          List.filterMap (ButterflyLB.recover B L s)
              (List.map (RangeParity.RankCompression.compress B L s)
                (RangeParity.Geometry.pack (4 * s.length) (4 * i) [q₀, q₁, q₂, q₃])) =
            [d]
```

### ButterflyLB.recover_last

```lean
∀ {B L : ℕ},
  0 < B →
    ∀ {s ds : List RangeParity.Geometry.Deposit} {d : RangeParity.Geometry.Deposit},
      RangeParity.RankCompression.Matches s (ds ++ [d]) →
        RangeParity.Geometry.Deposit.Valid B L d →
          List.filterMap (ButterflyLB.recover B L s)
              (List.map (RangeParity.RankCompression.compress B L s)
                (RangeParity.Geometry.pack (4 * s.length) (4 * ds.length) (RangeParity.Geometry.rawStream B L [d]))) =
            [d]
```

### ButterflyLB.recover_stream

```lean
∀ {B L : ℕ},
  0 < B →
    ∀ {s ds : List RangeParity.Geometry.Deposit},
      RangeParity.RankCompression.Matches s ds →
        (∀ e ∈ ds, RangeParity.Geometry.Deposit.Valid B L e) →
          List.filterMap (ButterflyLB.recover B L s) (RangeParity.RankCompression.stream B L s ds) = ds
```

### ButterflyLB.pack_x_nodup

```lean
∀ (w start : ℕ) (ps : List RangeParity.Geometry.Point),
  start + ps.length ≤ w → (List.map Prod.fst (RangeParity.Geometry.pack w start ps)).Nodup
```

### ButterflyLB.x_nodup

```lean
∀ {s ds : List RangeParity.Geometry.Deposit} (B L : ℕ),
  RangeParity.RankCompression.Matches s ds → (List.map Prod.fst (RangeParity.RankCompression.stream B L s ds)).Nodup
```

### ButterflyLB.Machine

```lean
ℕ → ℕ → ℕ → ℕ → ℕ → Type
```

### ButterflyLB.Last

```lean
ℕ → ℕ → ℕ → ℕ → ℕ → Type
```

### ButterflyLB.step

```lean
{B L a w r : ℕ} →
  ButterflyLB.Machine B L a w r → Audit.Snapshot a w r → RangeParity.Geometry.Deposit → Audit.Mem a w × Audit.Word r × ℕ
```

### ButterflyLB.run

```lean
{B L a w r : ℕ} →
  ButterflyLB.Machine B L a w r → List RangeParity.Geometry.Deposit → Audit.Snapshot a w r
```

### ButterflyLB.ask

```lean
{B L a w r : ℕ} →
  ButterflyLB.Machine B L a w r → List RangeParity.Geometry.Deposit → RangeParity.ExposureDigits.Query L B → Bool × ℕ
```

### ButterflyLB.finish

```lean
{B L a w r : ℕ} →
  ButterflyLB.Machine B L a w r →
    ButterflyLB.Last B L a w r →
      List RangeParity.Geometry.Deposit → RangeParity.ExposureDigits.Query L B → Option Bool × ℕ
```

### ButterflyLB.total

```lean
{B L a w r : ℕ} → ButterflyLB.Machine B L a w r → ButterflyLB.Last B L a w r
```

### ButterflyLB.answer

```lean
{B L : ℕ} → List RangeParity.Geometry.Deposit → RangeParity.ExposureDigits.Query L B → Bool
```

### ButterflyLB.answer_snoc

```lean
∀ {B L : ℕ} (l : List RangeParity.Geometry.Deposit) (e : RangeParity.Geometry.Deposit)
  (q : RangeParity.ExposureDigits.Query L B),
  ButterflyLB.answer (l ++ [e]) q =
    (ButterflyLB.answer l q ^^ e.bit && RangeParity.Geometry.traverses B L (RangeParity.ExposureDigits.coordinates q) e)
```

### ButterflyLB.full

```lean
(p : RangeParity.Online.Params) → p.Table → List RangeParity.Geometry.Deposit
```

### ButterflyLB.legal_updates

```lean
∀ (p : RangeParity.Online.Params) (X : p.Table) (t : p.Mark),
  (ButterflyLB.full p X).length = 2 * p.N * p.L ∧
    (∀ e ∈ ButterflyLB.full p X, RangeParity.Geometry.Deposit.Valid p.B p.L e) ∧
      (p.deposits X t).length = (p.N + ↑t + 1) * p.L ∧ p.deposits X t <+: ButterflyLB.full p X
```

### ButterflyLB.updates

```lean
{a w r : ℕ} → (p : RangeParity.Online.Params) → ButterflyLB.Machine p.B p.L a w r → ℝ
```

### ButterflyLB.probes

```lean
{a w r : ℕ} → (p : RangeParity.Online.Params) → ButterflyLB.Machine p.B p.L a w r → ℝ
```

### ButterflyLB.probability

```lean
{a w r : ℕ} →
  (p : RangeParity.Online.Params) → ButterflyLB.Machine p.B p.L a w r → ButterflyLB.Last p.B p.L a w r → ℝ → ℝ
```

### ButterflyLB.decodeQuery

```lean
(p : RangeParity.Online.Params) → RangeParity.Geometry.Point → p.Coord
```

### ButterflyLB.decodeQuery_eq

```lean
∀ (p : RangeParity.Online.Params) (j : p.Ask),
  ButterflyLB.decodeQuery p (p.ask j) = p.coords j
```

### ButterflyLB.simulate

```lean
{a w r : ℕ} →
  (p : RangeParity.Online.Params) →
    (RangeParity.Geometry.Point → Option RangeParity.Geometry.Deposit) →
      ButterflyLB.Machine p.B p.L a w r → Audit.Machine a w r
```

### ButterflyLB.simulateLast

```lean
{a w r : ℕ} →
  (p : RangeParity.Online.Params) → ButterflyLB.Last p.B p.L a w r → Audit.Last a w r
```

### ButterflyLB.run_filter

```lean
∀ {a w r : ℕ} (p : RangeParity.Online.Params)
  (d : RangeParity.Geometry.Point → Option RangeParity.Geometry.Deposit) (M : ButterflyLB.Machine p.B p.L a w r)
  (l : List RangeParity.Geometry.Point),
  Audit.run (ButterflyLB.simulate p d M) l = ButterflyLB.run M (List.filterMap d l)
```

### ButterflyLB.bitEquiv

```lean
(p : RangeParity.Online.Params) → p.Source Unit ≃ p.Table
```

### ButterflyLB.stoppedEquiv

```lean
(p : RangeParity.Online.Params) → p.Source Unit × p.Mark ≃ p.Table × p.Mark
```

### ButterflyLB.answer_eq

```lean
∀ {n : ℕ} (p : RangeParity.Online.Params) (fit : 32 * (p.L + 1) * p.N + 1 ≤ n) (X : p.Table)
  (t : p.Mark) (j : p.Ask),
  Audit.parity (Audit.stopped (Audit.flatLaw p fit) ((), X) t) (p.ask j) =
    ButterflyLB.answer (p.deposits X t) (p.coords j)
```

### ButterflyLB.decode

```lean
RangeParity.Online.Params → RangeParity.Geometry.Point → Option RangeParity.Geometry.Deposit
```

### ButterflyLB.decode_prefix

```lean
∀ (p : RangeParity.Online.Params) (X : p.Table),
  ∀ b ≤ 2 * p.N,
    List.filterMap (ButterflyLB.decode p) ((RangeParity.Online.Params.MQ.plain p X).prefix b) =
      RangeParity.CyclicSchedule.stream (RangeParity.Online.Params.bpos p) X b
```

### ButterflyLB.translate

```lean
{a w r : ℕ} →
  (p : RangeParity.Online.Params) → ButterflyLB.Machine p.B p.L a w r → Audit.Machine a w r
```

### ButterflyLB.update_eq

```lean
∀ {a w r n : ℕ} (p : RangeParity.Online.Params) (fit : 32 * (p.L + 1) * p.N + 1 ≤ n)
  (M : ButterflyLB.Machine p.B p.L a w r),
  Audit.updates (Audit.flatLaw p fit) (ButterflyLB.translate p M) = ButterflyLB.updates p M
```

### ButterflyLB.stopped_run

```lean
∀ {a w r n : ℕ} (p : RangeParity.Online.Params) (fit : 32 * (p.L + 1) * p.N + 1 ≤ n)
  (M : ButterflyLB.Machine p.B p.L a w r) (X : p.Table) (t : p.Mark),
  Audit.run (ButterflyLB.translate p M) (Audit.stopped (Audit.flatLaw p fit) ((), X) t) =
    ButterflyLB.run M (p.deposits X t)
```

### ButterflyLB.reply_eq

```lean
∀ {a w r n : ℕ} (p : RangeParity.Online.Params) (fit : 32 * (p.L + 1) * p.N + 1 ≤ n)
  (M : ButterflyLB.Machine p.B p.L a w r) (R : ButterflyLB.Last p.B p.L a w r) (X : p.Table) (t : p.Mark) (j : p.Ask),
  Audit.finish (ButterflyLB.translate p M) (ButterflyLB.simulateLast p R)
      (Audit.stopped (Audit.flatLaw p fit) ((), X) t) (p.ask j) =
    ButterflyLB.finish M R (p.deposits X t) (p.coords j)
```

### ButterflyLB.probability_eq

```lean
∀ {a w r n : ℕ} (p : RangeParity.Online.Params) (fit : 32 * (p.L + 1) * p.N + 1 ≤ n)
  (M : ButterflyLB.Machine p.B p.L a w r) (R : ButterflyLB.Last p.B p.L a w r) (u : ℝ),
  Audit.probability (Audit.flatLaw p fit) (ButterflyLB.translate p M) (ButterflyLB.simulateLast p R) u =
    ButterflyLB.probability p M R u
```

### ButterflyLB.probes_eq

```lean
∀ {a w r n : ℕ} (p : RangeParity.Online.Params) (fit : 32 * (p.L + 1) * p.N + 1 ≤ n)
  (M : ButterflyLB.Machine p.B p.L a w r),
  Audit.probes (Audit.flatLaw p fit) (ButterflyLB.translate p M) = ButterflyLB.probes p M
```

### ButterflyLB.path_tail

```lean
∀ (C : ℝ),
  ∃ law,
    (∀ᶠ (n : ℕ) in Filter.atTop, RangeParity.Online.Recipe ⌈C⌉₊ n (law n) ∧ ButterflyLB.SizeBounds ⌈C⌉₊ n (law n)) ∧
      ∀ (ξ : ℝ),
        0 < ξ →
          ∃ c,
            0 < c ∧
              ∀ᶠ (n : ℕ) in Filter.atTop,
                have p := law n;
                have u := c * (Real.log ↑n / Real.log (Real.log ↑n)) ^ 2;
                ∀ (a w r : ℕ),
                  1 ≤ w →
                    ↑a ≤ Real.log ↑n ^ 2 →
                      ↑w ≤ Real.log ↑n ^ 2 →
                        ↑r ≤ Real.log ↑n ^ 2 →
                          ∀ (T : Type) [inst : MeasurableSpace T] (μ : MeasureTheory.Measure T)
                            [MeasureTheory.IsProbabilityMeasure μ] (F : T → ButterflyLB.Machine p.B p.L a w r)
                            (R : T → ButterflyLB.Last p.B p.L a w r),
                            MeasureTheory.Integrable (fun z => ButterflyLB.probability p (F z) (R z) u) μ →
                              MeasureTheory.Integrable (fun z => ButterflyLB.updates p (F z)) μ →
                                (∀ (X : p.Table) (t : p.Mark) (q : RangeParity.ExposureDigits.Query p.L p.B),
                                    ∀ᵐ (z : T) ∂μ,
                                      ∀ (v : Bool),
                                        (ButterflyLB.finish (F z) (R z) (p.deposits X t) q).1 = some v →
                                          v = ButterflyLB.answer (p.deposits X t) q) →
                                  ∫ (z : T), ButterflyLB.updates p (F z) ∂μ ≤ 8 * ↑p.N * ↑p.L * ↑w ^ C →
                                    ∫ (z : T), ButterflyLB.probability p (F z) (R z) u ∂μ < ξ
```

### ButterflyLB.total_reply

```lean
∀ {p : RangeParity.Online.Params} {a w r : ℕ} (M : ButterflyLB.Machine p.B p.L a w r)
  (l : List RangeParity.Geometry.Deposit) (q : p.Coord),
  (ButterflyLB.finish M (ButterflyLB.total M) l q).1 = some (ButterflyLB.ask M l q).1
```

### ButterflyLB.path_main

```lean
∀ (C : ℝ),
  ∃ c,
    0 < c ∧
      ∃ law,
        ∀ (A : ℝ),
          ∀ᶠ (n : ℕ) in Filter.atTop,
            let p := law n;
            RangeParity.Online.Recipe ⌈C⌉₊ n p ∧
              ButterflyLB.SizeBounds ⌈C⌉₊ n p ∧
                (∀ (X : p.Table) (t : p.Mark),
                    (ButterflyLB.full p X).length ≤ n ∧
                      (∀ e ∈ ButterflyLB.full p X, RangeParity.Geometry.Deposit.Valid p.B p.L e) ∧
                        p.deposits X t <+: ButterflyLB.full p X) ∧
                  ∀ (a w r : ℕ),
                    1 ≤ w →
                      ↑a ≤ A * Real.log ↑n →
                        ↑w ≤ A * Real.log ↑n →
                          ↑r ≤ A * Real.log ↑n →
                            ∀ (T : Type) [inst : MeasurableSpace T] (μ : MeasureTheory.Measure T)
                              [inst_1 : MeasureTheory.IsProbabilityMeasure μ]
                              (F : T → ButterflyLB.Machine p.B p.L a w r),
                              MeasureTheory.Integrable (fun z => ButterflyLB.probes p (F z)) μ →
                                MeasureTheory.Integrable (fun z => ButterflyLB.updates p (F z)) μ →
                                  (∀ (u : ℝ),
                                      MeasureTheory.Integrable
                                        (fun z => ButterflyLB.probability p (F z) (ButterflyLB.total (F z)) u) μ) →
                                    (∀ (X : p.Table) (t : p.Mark) (q : RangeParity.ExposureDigits.Query p.L p.B),
                                        ∀ᵐ (z : T) ∂μ,
                                          (ButterflyLB.ask (F z) (p.deposits X t) q).1 =
                                            ButterflyLB.answer (p.deposits X t) q) →
                                      ∫ (z : T), ButterflyLB.updates p (F z) ∂μ ≤ 2 * ↑p.N * ↑p.L * ↑w ^ C →
                                        c * (Real.log ↑n / Real.log (Real.log ↑n)) ^ 2 ≤
                                          ∫ (z : T), ButterflyLB.probes p (F z) ∂μ
```

### StabbingLB.Rectangle

```lean
Type
```

### StabbingLB.valid

```lean
ℕ → StabbingLB.Rectangle → Prop
```

### StabbingLB.contains

```lean
StabbingLB.Rectangle → Audit.Point → Bool
```

### StabbingLB.parity

```lean
List StabbingLB.Rectangle → Audit.Point → Bool
```

### StabbingLB.Inputs

```lean
ℕ → Type 1
```

### StabbingLB.Machine

```lean
ℕ → ℕ → ℕ → Type
```

### StabbingLB.step

```lean
{a w r : ℕ} →
  StabbingLB.Machine a w r → Audit.Snapshot a w r → StabbingLB.Rectangle → Audit.Snapshot a w r
```

### StabbingLB.run

```lean
{a w r : ℕ} → StabbingLB.Machine a w r → List StabbingLB.Rectangle → Audit.Snapshot a w r
```

### StabbingLB.ask

```lean
{a w r : ℕ} → StabbingLB.Machine a w r → List StabbingLB.Rectangle → Audit.Point → Bool × ℕ
```

### StabbingLB.stopped

```lean
{n : ℕ} → (e : StabbingLB.Inputs n) → e.X → e.S → List StabbingLB.Rectangle
```

### StabbingLB.updates

```lean
{a w r n : ℕ} → StabbingLB.Inputs n → StabbingLB.Machine a w r → ℝ
```

### StabbingLB.probes

```lean
{a w r n : ℕ} → StabbingLB.Inputs n → StabbingLB.Machine a w r → ℝ
```

### StabbingLB.fast

```lean
{a w r n : ℕ} → StabbingLB.Inputs n → StabbingLB.Machine a w r → ℝ → ℝ
```

### StabbingLB.corner

```lean
ℕ → Audit.Point → StabbingLB.Rectangle
```

### StabbingLB.corner_injective

```lean
∀ (n : ℕ), Function.Injective (StabbingLB.corner n)
```

### StabbingLB.corner_valid

```lean
∀ {n : ℕ} {p : Audit.Point}, Audit.inside n p → StabbingLB.valid n (StabbingLB.corner n p)
```

### StabbingLB.parity_map

```lean
∀ {n : ℕ} (l : List Audit.Point) {q : Audit.Point},
  Audit.inside n q → StabbingLB.parity (List.map (StabbingLB.corner n) l) q = Audit.parity l q
```

### StabbingLB.law

```lean
{n : ℕ} → Audit.Inputs n → StabbingLB.Inputs n
```

### StabbingLB.stopped_map

```lean
∀ {n : ℕ} (e : Audit.Inputs n) (x : e.X) (t : e.S),
  StabbingLB.stopped (StabbingLB.law e) x t = List.map (StabbingLB.corner n) (Audit.stopped e x t)
```

### StabbingLB.reduce

```lean
{a w r : ℕ} → ℕ → StabbingLB.Machine a w r → Audit.Machine a w r
```

### StabbingLB.run_map

```lean
∀ {a w r : ℕ} (n : ℕ) (M : StabbingLB.Machine a w r) (l : List Audit.Point),
  StabbingLB.run M (List.map (StabbingLB.corner n) l) = Audit.run (StabbingLB.reduce n M) l
```

### StabbingLB.ask_map

```lean
∀ {a w r : ℕ} (n : ℕ) (M : StabbingLB.Machine a w r) (l : List Audit.Point) (q : Audit.Point),
  StabbingLB.ask M (List.map (StabbingLB.corner n) l) q = Audit.ask (StabbingLB.reduce n M) l q
```

### StabbingLB.updates_eq

```lean
∀ {a w r n : ℕ} (e : Audit.Inputs n) (M : StabbingLB.Machine a w r),
  Audit.updates e (StabbingLB.reduce n M) = StabbingLB.updates (StabbingLB.law e) M
```

### StabbingLB.probes_eq

```lean
∀ {a w r n : ℕ} (e : Audit.Inputs n) (M : StabbingLB.Machine a w r),
  Audit.probes e (StabbingLB.reduce n M) = StabbingLB.probes (StabbingLB.law e) M
```

### StabbingLB.fast_eq

```lean
∀ {a w r n : ℕ} (e : Audit.Inputs n) (M : StabbingLB.Machine a w r) (u : ℝ),
  Audit.probability e (StabbingLB.reduce n M) (Audit.totalLast (StabbingLB.reduce n M)) u =
    StabbingLB.fast (StabbingLB.law e) M u
```

### StabbingLB.stabbing

```lean
∀ (C A : ℝ),
  1 ≤ C →
    ∃ c,
      0 < c ∧
        ∃ n₀,
          ∀ n ≥ n₀,
            ∃ e,
              ∀ (a w r : ℕ),
                1 ≤ w →
                  ↑a ≤ A * Real.log ↑n →
                    ↑w ≤ A * Real.log ↑n →
                      ↑r ≤ A * Real.log ↑n →
                        ∀ (T : Type) [inst : MeasurableSpace T] (μ : MeasureTheory.Measure T)
                          [MeasureTheory.IsProbabilityMeasure μ] (F : T → StabbingLB.Machine a w r),
                          MeasureTheory.Integrable (fun z => StabbingLB.probes e (F z)) μ →
                            MeasureTheory.Integrable (fun z => StabbingLB.updates e (F z)) μ →
                              (∀ (u : ℝ), MeasureTheory.Integrable (fun z => StabbingLB.fast e (F z) u) μ) →
                                (∀ (x : e.X) (t : e.S) (j : e.J),
                                    ∀ᵐ (z : T) ∂μ,
                                      (StabbingLB.ask (F z) (StabbingLB.stopped e x t) (e.query j)).1 =
                                        StabbingLB.parity (StabbingLB.stopped e x t) (e.query j)) →
                                  ∫ (z : T), StabbingLB.updates e (F z) ∂μ ≤ ↑e.m * ↑w ^ C →
                                    c * (Real.log ↑n / Real.log (Real.log ↑n)) ^ 2 ≤
                                      ∫ (z : T), StabbingLB.probes e (F z) ∂μ
```

### SelectionLB.IsRank

```lean
(ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ → Prop
```

### SelectionLB.len

```lean
ℕ → ℕ
```

### SelectionLB.offset

```lean
ℕ → Bool → ℕ
```

### SelectionLB.pad

```lean
ℕ → Bool → ℕ
```

### SelectionLB.base

```lean
ℕ → Bool → ℕ
```

### SelectionLB.marker

```lean
ℕ → ℕ → ℕ
```

### SelectionLB.seed

```lean
ℕ → Bool → ℕ → ℕ
```

### SelectionLB.slot

```lean
ℕ → Bool → Audit.Point → ℕ
```

### SelectionLB.val

```lean
ℕ → Audit.Point → ℕ
```

### SelectionLB.put

```lean
(ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
```

### SelectionLB.arr

```lean
ℕ → Bool → List Audit.Point → ℕ → ℕ
```

### SelectionLB.block

```lean
ℕ → Audit.Point → ℕ
```

### SelectionLB.kth

```lean
ℕ → Audit.Point → ℕ
```

### SelectionLB.plen

```lean
ℕ → Audit.Point → ℕ
```

### SelectionLB.extra

```lean
ℕ → Bool → Audit.Point → ℕ
```

### SelectionLB.start

```lean
ℕ → Bool → Audit.Point → ℕ
```

### SelectionLB.stop

```lean
ℕ → Bool → Audit.Point → ℕ
```

### SelectionLB.rank

```lean
ℕ → Bool → Audit.Point → ℕ
```

### SelectionLB.mask

```lean
ℕ → Bool → Audit.Point → Bool
```

### SelectionLB.offset_bounds

```lean
∀ (m : ℕ) (med : Bool),
  SelectionLB.pad m med ≤ SelectionLB.offset m med ∧ SelectionLB.offset m med ≤ 3 * SelectionLB.len m
```

### SelectionLB.marker_bound

```lean
∀ (m i : ℕ), i < (m + 1) ^ 2 → SelectionLB.marker m i < 4 * SelectionLB.len m
```

### SelectionLB.seed_le

```lean
∀ (m : ℕ) (med : Bool) (i : ℕ), SelectionLB.seed m med i ≤ 4 * SelectionLB.len m
```

### SelectionLB.seed_outside

```lean
∀ (m : ℕ) (med : Bool) (i : ℕ), 4 * SelectionLB.len m ≤ i → SelectionLB.seed m med i = 0
```

### SelectionLB.slot_lt

```lean
∀ (m : ℕ) (med : Bool) (p : Audit.Point),
  Audit.inside m p → SelectionLB.slot m med p < 4 * SelectionLB.len m
```

### SelectionLB.val_le

```lean
∀ (m : ℕ) (p : Audit.Point), SelectionLB.val m p ≤ 4 * SelectionLB.len m
```

### SelectionLB.seed_zero_slot

```lean
∀ (m : ℕ) (med : Bool) (p : Audit.Point),
  Audit.inside m p → SelectionLB.seed m med (SelectionLB.slot m med p) = 0
```

### SelectionLB.arr_nil

```lean
∀ (m : ℕ) (med : Bool), SelectionLB.arr m med [] = SelectionLB.seed m med
```

### SelectionLB.block_bound

```lean
∀ (m : ℕ) (q : Audit.Point), SelectionLB.block m q + m < (m + 1) ^ 2
```

### SelectionLB.kth_bound

```lean
∀ (m : ℕ) (q : Audit.Point),
  Audit.inside m q →
    1 ≤ SelectionLB.kth m q ∧ SelectionLB.kth m q ≤ SelectionLB.plen m q ∧ SelectionLB.plen m q ≤ SelectionLB.len m
```

### SelectionLB.extra_le

```lean
∀ (m : ℕ) (med : Bool) (q : Audit.Point),
  Audit.inside m q → SelectionLB.extra m med q ≤ SelectionLB.pad m med
```

### SelectionLB.query_valid

```lean
∀ (m : ℕ) (med : Bool) (q : Audit.Point),
  Audit.inside m q →
    SelectionLB.start m med q < SelectionLB.stop m med q ∧
      SelectionLB.stop m med q ≤ 4 * SelectionLB.len m ∧
        1 ≤ SelectionLB.rank m med q ∧
          SelectionLB.rank m med q ≤ SelectionLB.stop m med q - SelectionLB.start m med q ∧
            (med = true → SelectionLB.rank m med q = (SelectionLB.stop m med q - SelectionLB.start m med q + 1) / 2) ∧
              (med = false → SelectionLB.start m med q = 0)
```

### SelectionLB.dominated

```lean
List Audit.Point → Audit.Point → List Audit.Point
```

### SelectionLB.nodup_slots

```lean
∀ (m : ℕ) (med : Bool) (l : List Audit.Point),
  (∀ p ∈ l, Audit.inside m p) → (List.map Prod.fst l).Nodup → (List.map (SelectionLB.slot m med) l).Nodup
```

### SelectionLB.fold_other

```lean
∀ (m : ℕ) (med : Bool) (l : List Audit.Point) (A : ℕ → ℕ),
  ∀ i ∉ List.map (SelectionLB.slot m med) l,
    List.foldl (fun S p => SelectionLB.put S (SelectionLB.slot m med p) (SelectionLB.val m p)) A l i = A i
```

### SelectionLB.arr_other

```lean
∀ (m : ℕ) (med : Bool) (l : List Audit.Point),
  ∀ i ∉ List.map (SelectionLB.slot m med) l, SelectionLB.arr m med l i = SelectionLB.seed m med i
```

### SelectionLB.arr_at

```lean
∀ (m : ℕ) (med : Bool) (l : List Audit.Point),
  (∀ p ∈ l, Audit.inside m p) →
    (List.map Prod.fst l).Nodup → ∀ p ∈ l, SelectionLB.arr m med l (SelectionLB.slot m med p) = SelectionLB.val m p
```

### SelectionLB.arr_low

```lean
∀ (m : ℕ) (med : Bool) (l : List Audit.Point),
  ∀ i < SelectionLB.base m med, SelectionLB.arr m med l i = SelectionLB.seed m med i
```

### SelectionLB.hits_bound

```lean
∀ (m : ℕ) (l : List Audit.Point) (q : Audit.Point),
  (∀ p ∈ l, Audit.inside m p) →
    (List.map Prod.fst l).Nodup → Audit.inside m q → (SelectionLB.dominated l q).length ≤ q.1 ∧ q.1 ≤ m
```

### SelectionLB.marker_block

```lean
∀ (m : ℕ) (q : Audit.Point),
  ∀ s ≤ m, SelectionLB.marker m (SelectionLB.block m q + s) = (m - q.2) * (m + 2) + s + 1
```

### SelectionLB.val_cases

```lean
∀ (m : ℕ) (q p : Audit.Point),
  Audit.inside m p →
    ∀ s ≤ m,
      (p.2 ≤ q.2 → SelectionLB.marker m (SelectionLB.block m q + s) < SelectionLB.val m p) ∧
        (q.2 < p.2 → SelectionLB.val m p < SelectionLB.marker m (SelectionLB.block m q + s))
```

### SelectionLB.count_slots

```lean
∀ (m : ℕ) (med : Bool) (l : List Audit.Point) (q : Audit.Point),
  (∀ p ∈ l, Audit.inside m p) →
    (List.map Prod.fst l).Nodup →
      ∀ s ≤ m,
        {i ∈ Finset.Ico (SelectionLB.base m med) (SelectionLB.stop m med q) |
                SelectionLB.arr m med l i < SelectionLB.marker m (SelectionLB.block m q + s)}.card +
            (SelectionLB.dominated l q).length =
          q.1
```

### SelectionLB.marker_mono

```lean
∀ (m : ℕ), StrictMono (SelectionLB.marker m)
```

### SelectionLB.prefix_compare

```lean
∀ (m : ℕ) (med : Bool) (l : List Audit.Point),
  ∀ t < (m + 1) ^ 2,
    ∀ i < SelectionLB.base m med,
      (SelectionLB.arr m med l i < SelectionLB.marker m t ↔
          i < SelectionLB.pad m med ∨ SelectionLB.offset m med ≤ i ∧ i < SelectionLB.offset m med + t) ∧
        (SelectionLB.arr m med l i = SelectionLB.marker m t ↔ i = SelectionLB.offset m med + t)
```

### SelectionLB.prefix_count

```lean
∀ (m : ℕ) (med : Bool) (l : List Audit.Point) (q : Audit.Point),
  Audit.inside m q →
    ∀ t < (m + 1) ^ 2,
      {i ∈ Finset.Ico (SelectionLB.start m med q) (SelectionLB.base m med) |
            SelectionLB.arr m med l i < SelectionLB.marker m t}.card =
        SelectionLB.extra m med q + t
```

### SelectionLB.unique_value

```lean
∀ (m : ℕ) (med : Bool) (l : List Audit.Point) (q : Audit.Point),
  (∀ p ∈ l, Audit.inside m p) →
    (List.map Prod.fst l).Nodup →
      ∀ s ≤ m,
        ∀ (i : ℕ),
          SelectionLB.arr m med l i = SelectionLB.marker m (SelectionLB.block m q + s) →
            i = SelectionLB.offset m med + (SelectionLB.block m q + s)
```

### SelectionLB.forced

```lean
∀ (A : ℕ → ℕ) (i j k t p v : ℕ),
  SelectionLB.IsRank A i j k t →
    p ∈ Finset.Ico i j → A p = v → (∀ (a : ℕ), A a = v → a = p) → {a ∈ Finset.Ico i j | A a < v}.card + 1 = k → t = p
```

### SelectionLB.xor_mod

```lean
∀ (a b : ℕ), (decide ((a + b) % 2 = 1) ^^ decide (a % 2 = 1)) = decide (b % 2 = 1)
```

### SelectionLB.rank_correct

```lean
∀ (m : ℕ) (med : Bool) (l : List Audit.Point) (q : Audit.Point),
  (∀ p ∈ l, Audit.inside m p) →
    (List.map Prod.fst l).Nodup →
      Audit.inside m q →
        ∀ (t : ℕ),
          SelectionLB.IsRank (SelectionLB.arr m med l) (SelectionLB.start m med q) (SelectionLB.stop m med q)
              (SelectionLB.rank m med q) t →
            (decide (t % 2 = 1) ^^ SelectionLB.mask m med q) = Audit.parity l q
```

### SelectionLB.applyWrites

```lean
List Audit.Point → ℕ → ℕ
```

### SelectionLB.Legal

```lean
ℕ → List Audit.Point → Prop
```

### SelectionLB.encode

```lean
ℕ → Bool → Audit.Point → Audit.Point
```

### SelectionLB.write_positions

```lean
∀ (a : List Audit.Point) (is : List ℕ) (f : ℕ → ℕ) (i : ℕ),
  SelectionLB.applyWrites (a ++ List.map (fun j => (j, f j)) is) i = if i ∈ is then f i else SelectionLB.applyWrites a i
```

### SelectionLB.seed_exists

```lean
∀ (m n : ℕ) (med : Bool),
  4 * SelectionLB.len m ≤ n → ∃ l, SelectionLB.Legal n l ∧ SelectionLB.applyWrites l = SelectionLB.seed m med
```

### SelectionLB.writes_eq

```lean
∀ {m n : ℕ} {med : Bool} {l : List Audit.Point},
  4 * SelectionLB.len m ≤ n →
    ∀ (a : List Audit.Point),
      SelectionLB.Legal n a →
        SelectionLB.applyWrites a = SelectionLB.seed m med →
          (∀ p ∈ l, Audit.inside m p) →
            SelectionLB.Legal n (a ++ List.map (SelectionLB.encode m med) l) ∧
              SelectionLB.applyWrites (a ++ List.map (SelectionLB.encode m med) l) = SelectionLB.arr m med l ∧
                ∃ b,
                  b.length = l.length ∧
                    SelectionLB.Legal n (a ++ List.map (SelectionLB.encode m med) l ++ b) ∧
                      SelectionLB.applyWrites (a ++ List.map (SelectionLB.encode m med) l ++ b) = SelectionLB.seed m med
```

### SelectionLB.rescale

```lean
∀ (m₀ : ℕ),
  ∀ᶠ (n : ℕ) in Filter.atTop,
    ∃ m,
      m₀ ≤ m ∧
        4 * ((m + 1) ^ 2 + m) ≤ n ∧
          (m + 1) * (m + 2) + 1 ≤ n ∧
            Real.log ↑n ≤ 5 * Real.log ↑m ∧
              (Real.log ↑n / Real.log (Real.log ↑n)) ^ 2 ≤ 25 * (Real.log ↑m / Real.log (Real.log ↑m)) ^ 2
```

### SelectionLB.warm

```lean
∀ {X : Type} (P : List X → Prop) (cost : List X → ℝ) (W : ℝ),
  1 ≤ W →
    (∃ a, P a) →
      (∀ (a : List X), P a → cost a ≤ ↑a.length * W) →
        ∃ a,
          P a ∧
            ∀ (l b : List X),
              P (a ++ l ++ b) → b.length = l.length → 1 ≤ l.length → cost (a ++ l ++ b) - cost a ≤ 3 * ↑l.length * W
```

### SelectionLB.uniform_integral

```lean
∀ {T X : Type} [inst : MeasurableSpace T] (μ : MeasureTheory.Measure T)
  [MeasureTheory.IsProbabilityMeasure μ] [inst_2 : Fintype X] [Nonempty X] (f : X → T → ℝ),
  (∀ (x : X), MeasureTheory.Integrable (f x) μ) →
    ∀ {v : ℝ},
      (∀ (x : X), ∫ (z : T), f x z ∂μ ≤ v) →
        MeasureTheory.Integrable (fun z => Audit.uniform fun x => f x z) μ ∧
          ∫ (z : T), Audit.uniform fun x => f x z ∂μ ≤ v
```

### SelectionLB.Machine

```lean
ℕ → ℕ → ℕ → Type
```

### SelectionLB.step

```lean
{a w r : ℕ} →
  SelectionLB.Machine a w r → Audit.Snapshot a w r → Audit.Point → Audit.Mem a w × Audit.Word r × ℕ
```

### SelectionLB.run

```lean
{a w r : ℕ} → SelectionLB.Machine a w r → List Audit.Point → Audit.Snapshot a w r
```

### SelectionLB.work

```lean
{a w r : ℕ} → SelectionLB.Machine a w r → List Audit.Point → ℝ
```

### SelectionLB.ask

```lean
{a w r : ℕ} → SelectionLB.Machine a w r → List Audit.Point → ℕ → ℕ → ℕ → Bool × ℕ
```

### SelectionLB.Valid

```lean
ℕ → Bool → ℕ → ℕ → ℕ → Prop
```

### SelectionLB.Guarantee

```lean
{a w r : ℕ} →
  {T : Type} →
    [inst : MeasurableSpace T] → ℕ → Bool → ℝ → ℝ → MeasureTheory.Measure T → (T → SelectionLB.Machine a w r) → Prop
```

### SelectionLB.flip

```lean
{a w : ℕ} →
  Bool →
    RangeParity.Replay.Tree (Audit.Word a) (Audit.Word w) Bool →
      RangeParity.Replay.Tree (Audit.Word a) (Audit.Word w) Bool
```

### SelectionLB.flip_eval

```lean
∀ {a w : ℕ} (b : Bool) (q : RangeParity.Replay.Tree (Audit.Word a) (Audit.Word w) Bool)
  (s : Audit.Mem a w), (Audit.eval (SelectionLB.flip b q) s).2 = ((Audit.eval q s).2.1 ^^ b, (Audit.eval q s).2.2)
```

### SelectionLB.reduce

```lean
{a w r : ℕ} → ℕ → Bool → List Audit.Point → SelectionLB.Machine a w r → Audit.Machine a w r
```

### SelectionLB.run_snoc

```lean
∀ {a w r : ℕ} (F : SelectionLB.Machine a w r) (l : List Audit.Point) (p : Audit.Point),
  SelectionLB.run F (l ++ [p]) = SelectionLB.step F (SelectionLB.run F l) p
```

### SelectionLB.reduced_run

```lean
∀ {a w r : ℕ} (m : ℕ) (med : Bool) (pre l : List Audit.Point)
  (F : SelectionLB.Machine a w r),
  have s := Audit.run (SelectionLB.reduce m med pre F) l;
  SelectionLB.run F (pre ++ List.map (SelectionLB.encode m med) l) = (s.1, s.2.1, (SelectionLB.run F pre).2.2 + s.2.2)
```

### SelectionLB.reduced_ask

```lean
∀ {a w r : ℕ} (m : ℕ) (med : Bool) (pre l : List Audit.Point) (q : Audit.Point)
  (F : SelectionLB.Machine a w r),
  have t :=
    SelectionLB.ask F (pre ++ List.map (SelectionLB.encode m med) l) (SelectionLB.start m med q)
      (SelectionLB.stop m med q) (SelectionLB.rank m med q);
  Audit.ask (SelectionLB.reduce m med pre F) l q = (t.1 ^^ SelectionLB.mask m med q, t.2)
```

### SelectionLB.work_mono

```lean
∀ {a w r : ℕ} (F : SelectionLB.Machine a w r) (l b : List Audit.Point),
  SelectionLB.work F l ≤ SelectionLB.work F (l ++ b)
```

### SelectionLB.reduced_work

```lean
∀ {a w r : ℕ} (m : ℕ) (med : Bool) (pre l : List Audit.Point)
  (F : SelectionLB.Machine a w r),
  ↑(Audit.cost (SelectionLB.reduce m med pre F) l) =
    SelectionLB.work F (pre ++ List.map (SelectionLB.encode m med) l) - SelectionLB.work F pre
```

### SelectionLB.initial_history

```lean
∀ {a w r m n : ℕ} {C tq : ℝ} {med : Bool} {T : Type} [inst : MeasurableSpace T]
  (μ : MeasureTheory.Measure T) (F : T → SelectionLB.Machine a w r),
  4 * SelectionLB.len m ≤ n →
    2 ≤ w →
      1 ≤ C →
        SelectionLB.Guarantee n med C tq μ F →
          ∃ pre,
            SelectionLB.Legal n pre ∧
              SelectionLB.applyWrites pre = SelectionLB.seed m med ∧
                ∀ (l : List Audit.Point),
                  (∀ p ∈ l, Audit.inside m p) →
                    1 ≤ l.length →
                      MeasureTheory.Integrable (fun z => ↑(Audit.cost (SelectionLB.reduce m med pre (F z)) l)) μ ∧
                        ∫ (z : T), ↑(Audit.cost (SelectionLB.reduce m med pre (F z)) l) ∂μ ≤ ↑l.length * ↑w ^ (⌈C⌉₊ + 2)
```

### SelectionLB.bounds

```lean
∀ {a w r m n : ℕ} {C tq : ℝ} {med : Bool} {T : Type} [inst : MeasurableSpace T]
  (μ : MeasureTheory.Measure T) [MeasureTheory.IsProbabilityMeasure μ] (F : T → SelectionLB.Machine a w r),
  4 * SelectionLB.len m ≤ n →
    2 ≤ w →
      1 ≤ C →
        SelectionLB.Guarantee n med C tq μ F →
          ∀ (e : Audit.Inputs m),
            (∀ (x : e.X), (List.map Prod.fst (e.points x)).Nodup) →
              ∃ G,
                MeasureTheory.Integrable (fun z => Audit.probes e (G z)) μ ∧
                  MeasureTheory.Integrable (fun z => Audit.updates e (G z)) μ ∧
                    (∀ (x : e.X) (t : e.S) (j : e.J),
                        ∀ᵐ (z : T) ∂μ,
                          (Audit.ask (G z) (Audit.stopped e x t) (e.query j)).1 =
                            Audit.parity (Audit.stopped e x t) (e.query j)) ∧
                      ∫ (z : T), Audit.updates e (G z) ∂μ ≤ ↑e.m * ↑w ^ (⌈C⌉₊ + 2) ∧
                        ∫ (z : T), Audit.probes e (G z) ∂μ ≤ tq
```

### SelectionLB.columns

```lean
∀ {m : ℕ} (p : RangeParity.Online.Params) (fit : 32 * (p.L + 1) * p.N + 1 ≤ m)
  (x : (Audit.flatLaw p fit).X), (List.map Prod.fst ((Audit.flatLaw p fit).points x)).Nodup
```

### SelectionLB.LowerBound

```lean
Bool → ℝ → ℝ → Prop
```

### SelectionLB.order_statistics

```lean
∀ (med : Bool) (C A : ℝ), 1 ≤ C → 0 ≤ A → SelectionLB.LowerBound med C A
```

### SelectionLB.prefix_selection

```lean
∀ (C A : ℝ), 1 ≤ C → 0 ≤ A → SelectionLB.LowerBound false C A
```

### SelectionLB.range_median

```lean
∀ (C A : ℝ), 1 ≤ C → 0 ≤ A → SelectionLB.LowerBound true C A
```

### SelectionLB.IndexMachine

```lean
ℕ → ℕ → ℕ → Type
```

### SelectionLB.indexBit

```lean
{a w : ℕ} →
  RangeParity.Replay.Tree (Audit.Word a) (Audit.Word w) ℕ → RangeParity.Replay.Tree (Audit.Word a) (Audit.Word w) Bool
```

### SelectionLB.indexBit_eval

```lean
∀ {a w : ℕ} (q : RangeParity.Replay.Tree (Audit.Word a) (Audit.Word w) ℕ)
  (s : Audit.Mem a w),
  (Audit.eval (SelectionLB.indexBit q) s).2 = (decide ((Audit.eval q s).2.1 % 2 = 1), (Audit.eval q s).2.2)
```

### SelectionLB.toParity

```lean
{a w r : ℕ} → SelectionLB.IndexMachine a w r → SelectionLB.Machine a w r
```

### SelectionLB.indexAsk

```lean
{a w r : ℕ} → SelectionLB.IndexMachine a w r → List Audit.Point → ℕ → ℕ → ℕ → ℕ × ℕ
```

### SelectionLB.ask_toParity

```lean
∀ {a w r : ℕ} (M : SelectionLB.IndexMachine a w r) (l : List Audit.Point) (i j k : ℕ),
  SelectionLB.ask (SelectionLB.toParity M) l i j k =
    (decide ((SelectionLB.indexAsk M l i j k).1 % 2 = 1), (SelectionLB.indexAsk M l i j k).2)
```

### SelectionLB.IndexGuarantee

```lean
{a w r : ℕ} →
  {T : Type} →
    [inst : MeasurableSpace T] →
      ℕ → Bool → ℝ → ℝ → MeasureTheory.Measure T → (T → SelectionLB.IndexMachine a w r) → Prop
```

### SelectionLB.parity_guarantee

```lean
∀ {a w r n : ℕ} {C tq : ℝ} {med : Bool} {T : Type} [inst : MeasurableSpace T]
  {μ : MeasureTheory.Measure T} {F : T → SelectionLB.IndexMachine a w r},
  SelectionLB.IndexGuarantee n med C tq μ F → SelectionLB.Guarantee n med C tq μ fun z => SelectionLB.toParity (F z)
```

### SelectionLB.IndexLowerBound

```lean
Bool → ℝ → ℝ → Prop
```

### SelectionLB.index_lower_bound

```lean
∀ (med : Bool) (C A : ℝ), 1 ≤ C → 0 ≤ A → SelectionLB.IndexLowerBound med C A
```

### SelectionLB.prefix_selection_index

```lean
∀ (C A : ℝ), 1 ≤ C → 0 ≤ A → SelectionLB.IndexLowerBound false C A
```

### SelectionLB.range_median_index

```lean
∀ (C A : ℝ), 1 ≤ C → 0 ≤ A → SelectionLB.IndexLowerBound true C A
```
