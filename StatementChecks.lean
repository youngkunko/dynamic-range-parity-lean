import RangeParityV6

/-!
# Checks of the statements in `RangeParityV6.lean`

This file proves no new lower bound. It checks that the main theorems say
what they are meant to say, and that their assumptions can be met.

* `ButterflyLB.answer_eq_labels`: the answer in Theorems 1.1 and 3.1 is the
  parity of the current labels on the L paths, as in Problem 2.
* `SelectionLB.isRank_iff`: `IsRank` describes the k-th smallest entry.
* `ButterflyLB.path_main_tight`: the assumptions of Theorem 1.1 can be met,
  and its bound is tight.
* `ButterflyLB.path_tail_assumptions`, `Audit.assumptions_met`,
  `Audit.tail_assumptions_met`, `StabbingLB.assumptions_met` and
  `SelectionLB.guarantees_met`: the assumptions of Theorem 3.1 and of
  Corollaries 1.2, A.2 and 1.3 can be met.

The data structures used here are the obvious ones, with one cell for each
edge, point, rectangle or array entry. Assumptions are collected in structures
such as `ButterflyLB.MainAssumptions`. The theorems ending in `_restated` show
that these structures imply the assumptions of the original theorems.
-/

namespace ModelChecks
open RangeParity.Replay
open Audit (Word Mem eval)
noncomputable section

variable {a w : ℕ} {V : Type}

/-- Read the listed cells in order, then answer from the words just read.
Cells that were not read count as zero. -/
def scan : List (Word a) → (Mem a w → V) → Tree (Word a) (Word w) V
  | [], f => .halt (f (fun _ => 0))
  | i :: is, f => .read i (fun v => scan is (fun m => f (fun j => if j = i then v else m j)))

theorem scan_spec (is : List (Word a)) (f : Mem a w → V) (m : Mem a w) :
    (eval (scan is f) m).2 = (f (fun j => if j ∈ is then m j else 0), is.length) := by
  induction is generalizing f with
  | nil => simp [scan,eval]
  | cons i is ih =>
    rw [scan,eval]
    simp only [ih, List.length_cons, Prod.mk.injEq, and_true]
    apply congrArg f
    funext j
    by_cases h : j = i <;> simp [h]

/-- The XOR of a list of bits. -/
def xorAll (l : List Bool) : Bool := l.foldr (fun b c => (b ^^ c)) false

@[simp] theorem xorAll_nil : xorAll [] = false := rfl

@[simp] theorem xorAll_cons (b : Bool) (l : List Bool) :
    xorAll (b :: l) = (b ^^ xorAll l) := rfl

theorem xorAll_append (l l' : List Bool) : xorAll (l ++ l') = (xorAll l ^^ xorAll l') := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem xorAll_xor {α : Type} (l : List α) (f g : α → Bool) :
    xorAll (l.map fun x => (f x ^^ g x)) = (xorAll (l.map f) ^^ xorAll (l.map g)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, xorAll_cons, ih]
    cases f x <;> cases g x <;> cases xorAll (l.map f) <;> cases xorAll (l.map g) <;> rfl

theorem xorAll_false {α : Type} (l : List α) : xorAll (l.map fun _ => false) = false := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, xorAll_cons, ih]; rfl

theorem xorAll_single {α : Type} [DecidableEq α] {l : List α} (h : l.Nodup) (x : α) (b : Bool) :
    xorAll (l.map fun y => (b && decide (x = y))) = (b && decide (x ∈ l)) := by
  cases b with
  | false => simpa using xorAll_false l
  | true =>
    induction l with
    | nil => rfl
    | cons y l ih =>
      rw [List.nodup_cons] at h
      have := ih h.2
      simp only [Bool.true_and] at this ⊢
      rw [List.map_cons, xorAll_cons, this]
      by_cases hx : x = y
      · subst hx
        simp [h.1]
      · simp [hx]

/-- Quotient and remainder are determined by the sum. -/
theorem digits_unique {M q q' s s' : ℕ} (hs : s < M) (hs' : s' < M)
    (h : q*M + s = q'*M + s') : q = q' ∧ s = s' := by
  have key : ∀ {x y u v : ℕ}, u < M → x*M + u = y*M + v → ¬ x < y := by
    intro x y u v hu he hlt
    have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at this
    omega
  have hq : q = q' := le_antisymm (not_lt.mp (key hs' h.symm)) (not_lt.mp (key hs h))
  subst hq
  exact ⟨rfl, by omega⟩

end
end ModelChecks

/-! ## Problem 2 and the trivial data structure -/
namespace ButterflyLB
open RangeParity Geometry ExposureDigits Replay ModelChecks
noncomputable section

variable {B L a w r : ℕ}

/-- The edge of an update, without its bit. -/
def edgeOf (e : Deposit) : Deposit := {e with bit := false}

/-- The current label of the edge of `e`: the XOR of the bits of all
updates at this edge. -/
def label (l : List Deposit) (e : Deposit) : Bool :=
  xorAll ((l.filter fun d => edgeOf d = edgeOf e).map Deposit.bit)

/-- The edges used by the query (x,y). In the butterfly of depth d+1 and in
layer j+1 the path uses the prefixes of x of length d+1-j and of y of length
j+1. Prefixes are written as integers. -/
def path (q : Query L B) : List Deposit :=
  (List.range L).flatMap fun d => (List.range (d+1)).map fun j =>
    ⟨d+1, j+1, value q.1 (d+1-j), value q.2 (j+1), false⟩

theorem label_snoc (l : List Deposit) (d e : Deposit) :
    label (l ++ [d]) e = (label l e ^^ (d.bit && decide (edgeOf d = edgeOf e))) := by
  unfold label
  rw [List.filter_append, List.map_append, xorAll_append]
  by_cases h : edgeOf d = edgeOf e <;> simp [h]

theorem path_length (q : Query L B) : (path q).length = L*(L+1)/2 := by
  have h : ∀ n : ℕ, 2 * ((List.range n).map fun d => d+1).sum = n*(n+1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Nat.mul_add, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  have hl : (path q).length = ((List.range L).map fun d => d+1).sum := by
    simp [path, List.length_flatMap]
  have := h L
  omega

theorem mem_path (q : Query L B) (e : Deposit) (he : e.Valid B L) :
    edgeOf e ∈ path q ↔ value q.1 e.sourceDigits = e.src ∧ value q.2 e.layer = e.dst := by
  obtain ⟨h1, h2, h3, _, _⟩ := he
  simp only [path, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨d, _, j, hj, h⟩
    rw [edgeOf, Deposit.mk.injEq] at h
    obtain ⟨hd, hl, hs, ht, _⟩ := h
    have hdig : e.sourceDigits = d+1-j := by
      unfold Deposit.sourceDigits
      omega
    rw [hdig, ← hl]
    exact ⟨hs, ht⟩
  · rintro ⟨hs, ht⟩
    refine ⟨e.depth-1, by omega, e.layer-1, by omega, ?_⟩
    have hdig : e.depth-1+1-(e.layer-1) = e.sourceDigits := by
      unfold Deposit.sourceDigits
      omega
    rw [hdig, show e.layer-1+1 = e.layer by omega, show e.depth-1+1 = e.depth by omega, hs, ht]
    rfl

theorem path_valid (q : Query L B) : ∀ e ∈ path q, e.Valid B L := by
  intro e he
  simp only [path, List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨d, hd, j, hj, rfl⟩ := he
  refine ⟨Nat.succ_le_succ (Nat.zero_le j), hj, hd, ?_,
    value_lt _ (le_trans (Nat.succ_le_of_lt hj) hd)⟩
  have hdig : (Deposit.mk (d+1) (j+1) (value q.1 (d+1-j)) (value q.2 (j+1)) false).sourceDigits
      = d+1-j := by
    unfold Deposit.sourceDigits
    simp
  rw [hdig]
  exact value_lt _ (by omega)

theorem path_edgeOf (q : Query L B) : ∀ e ∈ path q, edgeOf e = e := by
  intro e he
  simp only [path, List.mem_flatMap, List.mem_range, List.mem_map] at he
  obtain ⟨d, _, j, _, rfl⟩ := he
  rfl

theorem path_nodup (q : Query L B) : (path q).Nodup := by
  rw [path, List.nodup_flatMap]
  constructor
  · intro d _
    refine List.Nodup.map ?_ List.nodup_range
    intro j j' h
    simp only [Deposit.mk.injEq] at h
    omega
  · refine List.nodup_range.imp ?_
    intro d d' hne e he he'
    simp only [List.mem_map] at he he'
    obtain ⟨j, _, rfl⟩ := he
    obtain ⟨j', _, h⟩ := he'
    simp only [Deposit.mk.injEq] at h
    omega

/-- A path uses the edge of an update exactly when `traverses` says so. -/
theorem traverses_iff (hB : 0 < B) (q : Query L B) (e : Deposit) (he : e.Valid B L) :
    traverses B L (coordinates q) e = decide (edgeOf e ∈ path q) := by
  have hs : e.sourceDigits ≤ L := by
    unfold Deposit.sourceDigits
    unfold Deposit.Valid at he
    omega
  have hl : e.layer ≤ L := he.2.1.trans he.2.2.1
  have h : decide (edgeOf e ∈ path q) =
      (decide (value q.1 e.sourceDigits = e.src) && decide (value q.2 e.layer = e.dst)) := by
    rw [← Bool.decide_and]
    exact decide_eq_decide.mpr (mem_path q e he)
  rw [h]
  simp only [traverses, coordinates, leading, value_div hB q.1 hs le_rfl,
    value_div hB q.2 hl le_rfl]

/-- The answer used in Theorems 1.1 and 3.1 is the answer of Problem 2: the
parity of the current labels on the L paths. -/
theorem answer_eq_labels (hB : 0 < B) (l : List Deposit) (hl : ∀ e ∈ l, e.Valid B L)
    (q : Query L B) : answer l q = xorAll ((path q).map (label l)) := by
  induction l using List.reverseRecOn with
  | nil =>
    have h : label [] = fun _ => false := rfl
    rw [h, xorAll_false]
    rfl
  | append_singleton l d ih =>
    have hd := hl d (by simp)
    rw [answer_snoc, ih (fun e he => hl e (List.mem_append_left _ he)), traverses_iff hB q d hd]
    have h : (path q).map (label (l ++ [d])) =
        (path q).map fun e => (label l e ^^ (d.bit && decide (edgeOf d = e))) := by
      apply List.map_congr_left
      intro e he
      rw [label_snoc, path_edgeOf q e he]
    rw [h, xorAll_xor, xorAll_single (path_nodup q)]

end
end ButterflyLB

/-! ## One cell for each edge -/
namespace ButterflyLB
open RangeParity Geometry ExposureDigits Replay ModelChecks
noncomputable section

variable {B L a w r : ℕ}

/-- The position of an edge when the edges are ordered by depth, layer,
source prefix and target prefix. -/
def index (B : ℕ) (e : Deposit) : ℕ :=
  WindowCost.offset B e.depth +
    ((e.layer-1) * B^(e.depth+1) + (e.src * B^e.layer + e.dst))

private theorem prefixes_lt {e : Deposit} (he : e.Valid B L) :
    e.src * B^e.layer + e.dst < B^(e.depth+1) := by
  obtain ⟨h1, h2, _, hs, ht⟩ := he
  calc
    _ < e.src * B^e.layer + B^e.layer := Nat.add_lt_add_left ht _
    _ = (e.src+1) * B^e.layer := (Nat.succ_mul _ _).symm
    _ ≤ B^e.sourceDigits * B^e.layer := Nat.mul_le_mul_right _ hs
    _ = B^(e.depth+1) := by
      rw [← pow_add]
      congr 1
      unfold Deposit.sourceDigits
      omega

theorem index_lt {e : Deposit} (he : e.Valid B L) :
    index B e < WindowCost.offset B (e.depth+1) := by
  have h := prefixes_lt he
  obtain ⟨h1, h2, _, _, _⟩ := he
  rw [WindowCost.offset_succ, index]
  apply Nat.add_lt_add_left
  calc
    _ < (e.layer-1) * B^(e.depth+1) + B^(e.depth+1) := Nat.add_lt_add_left h _
    _ = (e.layer-1+1) * B^(e.depth+1) := (Nat.succ_mul _ _).symm
    _ ≤ e.depth * B^(e.depth+1) := Nat.mul_le_mul_right _ (by omega)
    _ = WindowCost.size B e.depth := by rw [WindowCost.size, pow_succ, Nat.mul_assoc]

theorem index_lt_edges {e : Deposit} (he : e.Valid B L) :
    index B e < WindowCost.offset B (L+1) :=
  (index_lt he).trans_le (WindowCost.offset_mono B (Nat.succ_le_succ he.2.2.1))

theorem index_inj {e e' : Deposit} (he : e.Valid B L) (he' : e'.Valid B L)
    (h : index B e = index B e') : edgeOf e = edgeOf e' := by
  have key : ∀ {x y : Deposit}, x.Valid B L → index B x = index B y → ¬ x.depth < y.depth := by
    intro x y hx hxy hlt
    have h1 := index_lt hx
    have h2 : WindowCost.offset B (x.depth+1) ≤ WindowCost.offset B y.depth :=
      WindowCost.offset_mono B hlt
    have h3 : WindowCost.offset B y.depth ≤ index B y := Nat.le_add_right _ _
    omega
  have hd : e.depth = e'.depth := le_antisymm (not_lt.mp (key he' h.symm)) (not_lt.mp (key he h))
  have hp := prefixes_lt he
  have hp' := prefixes_lt he'
  unfold index at h
  rw [← hd] at h hp'
  obtain ⟨hl, hr⟩ := digits_unique hp hp' (Nat.add_left_cancel h)
  have hl' : e.layer = e'.layer := by
    have := he.1
    have := he'.1
    omega
  have ht' := he'.2.2.2.2
  rw [← hl'] at hr ht'
  obtain ⟨hs, ht⟩ := digits_unique he.2.2.2.2 ht' hr
  unfold edgeOf
  rw [hd, hl', hs, ht]

/-- The cell of an edge. -/
def cell (a B : ℕ) (e : Deposit) : Audit.Word a :=
  if h : index B e < 2^a then ⟨index B e, h⟩ else 0

theorem cell_inj (ha : WindowCost.offset B (L+1) ≤ 2^a) {e e' : Deposit}
    (he : e.Valid B L) (he' : e'.Valid B L) (h : cell a B e = cell a B e') :
    edgeOf e = edgeOf e' := by
  rw [cell, cell, dif_pos ((index_lt_edges he).trans_le ha),
    dif_pos ((index_lt_edges he').trans_le ha)] at h
  exact index_inj he he' (congrArg Fin.val h)

theorem cell_edgeOf (e : Deposit) : cell a B (edgeOf e) = cell a B e := rfl

/-- A bit stored in a word. -/
def bitWord (hw : 1 ≤ w) (b : Bool) : Audit.Word w :=
  if b then ⟨1, Nat.one_lt_two_pow (by omega)⟩ else 0

theorem bitWord_val (hw : 1 ≤ w) (b : Bool) : decide ((bitWord hw b).val = 1) = b := by
  cases b <;> simp [bitWord]

/-- The trivial data structure. Every edge has its own cell. An update reads
and rewrites the cell of its edge. A query reads the cells on its paths. -/
def trivialMachine (B L : ℕ) (hw : 1 ≤ w) (a r : ℕ) : Machine B L a w r where
  initial _ := 0
  register := 0
  update s e := .read (cell a B e) fun v =>
    .write (cell a B e) (bitWord hw (decide (v.val = 1) ^^ e.bit)) (.halt s)
  query _ q := scan ((path q).map (cell a B)) fun m =>
    xorAll ((path q).map fun e => decide ((m (cell a B e)).val = 1))

theorem trivial_run (hw : 1 ≤ w) (ha : WindowCost.offset B (L+1) ≤ 2^a) (l : List Deposit)
    (hl : ∀ e ∈ l, e.Valid B L) :
    (run (trivialMachine B L hw a r) l).2.2 = 2 * l.length ∧
    ∀ e : Deposit, e.Valid B L →
      decide (((run (trivialMachine B L hw a r) l).1 (cell a B e)).val = 1) = label l e := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, fun e _ => ?_⟩
    simp [run, trivialMachine, label]
  | append_singleton l d ih =>
    obtain ⟨hc, hm⟩ := ih fun e he => hl e (List.mem_append_left _ he)
    have hd := hl d (by simp)
    have hs : run (trivialMachine B L hw a r) (l ++ [d]) =
        step (trivialMachine B L hw a r) (run (trivialMachine B L hw a r) l) d := by
      simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · rw [hs, List.length_append, List.length_singleton, Nat.mul_add, ← hc]
      rfl
    · intro e he
      rw [hs, label_snoc]
      change decide ((if cell a B e = cell a B d then
          bitWord hw
            (decide (((run (trivialMachine B L hw a r) l).1 (cell a B d)).val = 1) ^^ d.bit)
        else (run (trivialMachine B L hw a r) l).1 (cell a B e)).val = 1) = _
      by_cases h : edgeOf d = edgeOf e
      · have hce : cell a B e = cell a B d := by rw [← cell_edgeOf e, ← h, cell_edgeOf]
        rw [if_pos hce, bitWord_val, hm d hd]
        have hlab : label l d = label l e := by unfold label; rw [h]
        rw [hlab, decide_eq_true h, Bool.and_true]
      · have hce : cell a B e ≠ cell a B d := fun hc => h (cell_inj ha hd he hc.symm)
        rw [if_neg hce, hm e he, decide_eq_false h, Bool.and_false, Bool.xor_false]

/-- On every sequence of legal updates the trivial data structure is correct.
An update costs two probes and a query costs L(L+1)/2 probes. -/
theorem trivial_correct (hB : 0 < B) (hw : 1 ≤ w) (ha : WindowCost.offset B (L+1) ≤ 2^a)
    (l : List Deposit) (hl : ∀ e ∈ l, e.Valid B L) :
    (run (trivialMachine B L hw a r) l).2.2 = 2 * l.length ∧
    ∀ q : Query L B, ask (trivialMachine B L hw a r) l q = (answer l q, L*(L+1)/2) := by
  obtain ⟨hc, hm⟩ := trivial_run (r := r) hw ha l hl
  refine ⟨hc, fun q => ?_⟩
  change (Audit.eval (scan ((path q).map (cell a B)) fun m =>
    xorAll ((path q).map fun e => decide ((m (cell a B e)).val = 1)))
      (run (trivialMachine B L hw a r) l).1).2 = _
  rw [scan_spec, List.length_map, path_length, answer_eq_labels hB l hl]
  congr 2
  apply List.map_congr_left
  intro e he
  have hin : cell a B e ∈ (path q).map (cell a B) := List.mem_map_of_mem he
  simp only [hin, if_true]
  exact hm e (path_valid q e he)

end
end ButterflyLB

/-! ## The assumptions of Theorems 1.1 and 3.1 -/
namespace ModelChecks
open _root_.Filter

/-- For large n there is a word length b between 2 and (2k+1) ln n for which
b-bit addresses reach n^k cells. -/
theorem width_eventually (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ ∃ b : ℕ, 2 ≤ b ∧ (b:ℝ) ≤ (2*k+1)*Real.log n ∧ n^k ≤ 2^b := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually (eventually_ge_atTop 1)] with n hn h
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (2:ℝ) ≤ 2*k*Real.log n := by nlinarith
  refine ⟨hn, ⌈2*k*Real.log n⌉₊, ?_, ?_, ?_⟩
  · exact_mod_cast h2.trans (Nat.le_ceil _)
  · have := Nat.ceil_lt_add_one (show 0 ≤ 2*k*Real.log n by linarith)
    linarith
  · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hc := Nat.le_ceil (2*k*Real.log n)
    have hl2 : (1:ℝ)/2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    have hreal : (n:ℝ)^k ≤ (2:ℝ)^⌈2*k*Real.log n⌉₊ := by
      apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
      rw [Real.log_pow, Real.log_pow]
      calc
        (k:ℝ)*Real.log n = (2*k*Real.log n)*(1/2) := by ring
        _ ≤ (⌈2*k*Real.log n⌉₊:ℝ)*Real.log 2 :=
          mul_le_mul hc hl2 (by norm_num) (Nat.cast_nonneg _)
    exact_mod_cast hreal

end ModelChecks

namespace ButterflyLB
open RangeParity Geometry Online ExposureDigits Replay MeasureTheory ModelChecks
open _root_.Filter
noncomputable section

/-- Everything that Theorem 1.1 (`path_main`) assumes about a data structure
with word, address and register lengths at most A ln n. -/
structure MainAssumptions (C A : ℝ) (n : ℕ) (p : Params) {a w r : ℕ} {T : Type}
    [MeasurableSpace T] (μ : Measure T) (F : T → Machine p.B p.L a w r) : Prop where
  positive : 1 ≤ w
  addresses : (a:ℝ) ≤ A*Real.log n
  words : (w:ℝ) ≤ A*Real.log n
  registers : (r:ℝ) ≤ A*Real.log n
  probes_integrable : Integrable (fun z => probes p (F z)) μ
  updates_integrable : Integrable (fun z => updates p (F z)) μ
  events_integrable : ∀ u : ℝ, Integrable (fun z => probability p (F z) (total (F z)) u) μ
  exact : ∀ X t q, ∀ᵐ z ∂μ, (ask (F z) (p.deposits X t) q).1 = answer (p.deposits X t) q
  budget : (∫ z, updates p (F z) ∂μ) ≤ 2*(p.N:ℝ)*p.L*(w:ℝ)^C

/-- Theorem 1.1 with its assumptions collected in `MainAssumptions`. -/
theorem path_main_restated (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ law : ℕ → Params, ∀ A : ℝ, ∀ᶠ n : ℕ in atTop,
      Recipe ⌈C⌉₊ n (law n) ∧ SizeBounds ⌈C⌉₊ n (law n) ∧
      ∀ (a w r : ℕ) (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine (law n).B (law n).L a w r), MainAssumptions C A n (law n) μ F →
        c * (Real.log n / Real.log (Real.log n))^2 ≤ ∫ z, probes (law n) (F z) ∂μ := by
  obtain ⟨c, hc, law, h⟩ := path_main C
  refine ⟨c, hc, law, fun A => ?_⟩
  filter_upwards [h A] with n hn
  obtain ⟨hr, hs, _, hb⟩ := hn
  refine ⟨hr, hs, ?_⟩
  intro a w r T _ μ _ F H
  exact hb a w r H.positive H.addresses H.words H.registers T μ F H.probes_integrable
    H.updates_integrable H.events_integrable H.exact H.budget

/-- Everything that Theorem 3.1 (`path_tail`) assumes about a data structure
whose last query may abort. -/
structure TailAssumptions (C : ℝ) (n : ℕ) (p : Params) (u : ℝ) {a w r : ℕ} {T : Type}
    [MeasurableSpace T] (μ : Measure T) (F : T → Machine p.B p.L a w r)
    (R : T → Last p.B p.L a w r) : Prop where
  positive : 1 ≤ w
  addresses : (a:ℝ) ≤ (Real.log n)^2
  words : (w:ℝ) ≤ (Real.log n)^2
  registers : (r:ℝ) ≤ (Real.log n)^2
  event_integrable : Integrable (fun z => probability p (F z) (R z) u) μ
  updates_integrable : Integrable (fun z => updates p (F z)) μ
  exact : ∀ X t q, ∀ᵐ z ∂μ, ∀ v : Bool,
    (finish (F z) (R z) (p.deposits X t) q).1 = some v → v = answer (p.deposits X t) q
  budget : (∫ z, updates p (F z) ∂μ) ≤ 8*(p.N:ℝ)*p.L*(w:ℝ)^C

/-- Theorem 3.1 with its assumptions collected in `TailAssumptions`. -/
theorem path_tail_restated (C : ℝ) :
    ∃ law : ℕ → Params,
      (∀ᶠ n : ℕ in atTop, Recipe ⌈C⌉₊ n (law n) ∧ SizeBounds ⌈C⌉₊ n (law n)) ∧
      ∀ ξ : ℝ, 0 < ξ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        ∀ (a w r : ℕ) (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
          (F : T → Machine (law n).B (law n).L a w r) (R : T → Last (law n).B (law n).L a w r),
          TailAssumptions C n (law n) (c * (Real.log n / Real.log (Real.log n))^2) μ F R →
          (∫ z, probability (law n) (F z) (R z)
            (c * (Real.log n / Real.log (Real.log n))^2) ∂μ) < ξ := by
  obtain ⟨law, hl, h⟩ := path_tail C
  refine ⟨law, hl, fun ξ hξ => ?_⟩
  obtain ⟨c, hc, hb⟩ := h ξ hξ
  refine ⟨c, hc, ?_⟩
  filter_upwards [hb] with n hn
  intro a w r T _ μ _ F R H
  exact hn a w r H.positive H.addresses H.words H.registers T μ F R H.event_integrable
    H.updates_integrable H.exact H.budget

variable {a w r n : ℕ} (p : Params)

theorem edges_eq : WindowCost.offset p.B (p.L+1) = edges p := by
  rw [edges, WindowCost.offset, Finset.sum_range_succ']
  simp only [WindowCost.size, Nat.zero_mul, Nat.add_zero, Nat.mul_assoc, ← pow_succ]

theorem uniform_const {X : Type} [Fintype X] [Nonempty X] (v : ℝ) :
    Audit.uniform (fun _ : X => v) = v := by
  unfold Audit.uniform
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

variable (hw : 1 ≤ w) (ha : edges p ≤ 2^a)

include ha in
theorem trivial_updates : updates p (trivialMachine p.B p.L hw a r) = 4*(p.N:ℝ)*p.L := by
  have h : (fun X : p.Table => ((run (trivialMachine p.B p.L hw a r) (full p X)).2.2 : ℝ)) =
      fun _ => 4*(p.N:ℝ)*p.L := by
    funext X
    have hv := legal_updates p X ⟨0, p.npos⟩
    rw [(trivial_correct p.bpos hw ((edges_eq p).le.trans ha) _ hv.2.1).1, hv.1]
    push_cast
    ring
  rw [updates, h, uniform_const]

theorem deposits_valid (X : p.Table) (t : p.Mark) : ∀ e ∈ p.deposits X t, e.Valid p.B p.L :=
  fun e he => (legal_updates p X t).2.1 e ((legal_updates p X t).2.2.2.subset he)

include ha in
theorem trivial_probes :
    probes p (trivialMachine p.B p.L hw a r) = ((p.L*(p.L+1)/2 : ℕ) : ℝ) := by
  have h : (fun z : (p.Table × p.Mark) × p.Coord =>
      ((ask (trivialMachine p.B p.L hw a r) (p.deposits z.1.1 z.1.2) z.2).2 : ℝ)) =
      fun _ => ((p.L*(p.L+1)/2 : ℕ) : ℝ) := by
    funext z
    rw [(trivial_correct p.bpos hw ((edges_eq p).le.trans ha) _ (deposits_valid p _ _)).2]
  rw [probes, h, uniform_const]

include ha in
/-- The trivial data structure meets every assumption of Theorem 1.1. -/
theorem trivial_main {C A : ℝ} (hC : 1 ≤ C) (h2 : 2 ≤ w) (haA : (a:ℝ) ≤ A*Real.log n)
    (hwA : (w:ℝ) ≤ A*Real.log n) (hrA : (r:ℝ) ≤ A*Real.log n) :
    MainAssumptions C A n p (Measure.dirac ())
      (fun _ : Unit => trivialMachine p.B p.L hw a r) where
  positive := hw
  addresses := haA
  words := hwA
  registers := hrA
  probes_integrable := integrable_const _
  updates_integrable := integrable_const _
  events_integrable _ := integrable_const _
  exact X t q := .of_forall fun _ => by
    rw [(trivial_correct p.bpos hw ((edges_eq p).le.trans ha) _ (deposits_valid p X t)).2]
  budget := by
    rw [integral_dirac, trivial_updates p hw ha]
    have hw2 : (2:ℝ) ≤ (w:ℝ)^C := by
      have h2' : (2:ℝ) ≤ w := by exact_mod_cast h2
      exact h2'.trans (Real.self_le_rpow_of_one_le (by linarith) hC)
    have hp : 0 ≤ 2*(p.N:ℝ)*p.L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hw2 hp]

end
end ButterflyLB

namespace ButterflyLB
open RangeParity Geometry Online ExposureDigits Replay MeasureTheory ModelChecks
open _root_.Filter
noncomputable section

variable {a w r n : ℕ} (p : Params) (hw : 1 ≤ w) (ha : edges p ≤ 2^a)

include ha in
/-- The trivial data structure meets every assumption of Theorem 3.1. -/
theorem trivial_tail {C : ℝ} (hC : 1 ≤ C) (haA : (a:ℝ) ≤ (Real.log n)^2)
    (hwA : (w:ℝ) ≤ (Real.log n)^2) (hrA : (r:ℝ) ≤ (Real.log n)^2) (u : ℝ) :
    TailAssumptions C n p u (Measure.dirac ())
      (fun _ : Unit => trivialMachine p.B p.L hw a r)
      (fun _ => total (trivialMachine p.B p.L hw a r)) where
  positive := hw
  addresses := haA
  words := hwA
  registers := hrA
  event_integrable := integrable_const _
  updates_integrable := integrable_const _
  exact X t q := .of_forall fun _ v hv => by
    rw [total_reply (p := p),
      (trivial_correct p.bpos hw ((edges_eq p).le.trans ha) _ (deposits_valid p X t)).2] at hv
    exact (Option.some.inj hv).symm
  budget := by
    rw [integral_dirac, trivial_updates p hw ha]
    have hw2 : (1:ℝ) ≤ (w:ℝ)^C :=
      Real.one_le_rpow (by exact_mod_cast hw) (by linarith)
    have hp : 0 ≤ (p.N:ℝ)*p.L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hw2 hp]

/-- Theorem 1.1 is not vacuous, and its bound is tight. Under the law of the
theorem, one deterministic data structure with lengths at most 3 ln n meets
all assumptions. It is correct on every sequence of legal updates, an update
costs two probes and a query costs L(L+1)/2 probes. By the theorem this is at
least c D^2, and it is at most D^2, where D = ln n / ln ln n. -/
theorem path_main_tight (C : ℝ) (hC : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∃ law : ℕ → Params, ∀ᶠ n : ℕ in atTop,
      Recipe ⌈C⌉₊ n (law n) ∧ SizeBounds ⌈C⌉₊ n (law n) ∧
      ∃ (a w r : ℕ) (M : Machine (law n).B (law n).L a w r),
        MainAssumptions C 3 n (law n) (Measure.dirac ()) (fun _ : Unit => M) ∧
        (∀ l : List Deposit, (∀ e ∈ l, e.Valid (law n).B (law n).L) →
          (run M l).2.2 = 2 * l.length ∧
          ∀ q, ask M l q = (answer l q, (law n).L*((law n).L+1)/2)) ∧
        c * (Real.log n / Real.log (Real.log n))^2 ≤ (((law n).L*((law n).L+1)/2 : ℕ) : ℝ) ∧
        (((law n).L*((law n).L+1)/2 : ℕ) : ℝ) ≤ (Real.log n / Real.log (Real.log n))^2 := by
  obtain ⟨c, hc, law, h⟩ := path_main_restated C
  refine ⟨c, hc, law, ?_⟩
  filter_upwards [h 3, width_eventually 1 le_rfl] with n hn hb
  obtain ⟨hr, hs, hlow⟩ := hn
  obtain ⟨_, b, h2, hb, hsize⟩ := hb
  have hb3 : (b:ℝ) ≤ 3*Real.log n := by
    norm_num at hb
    exact hb
  have hw : 1 ≤ b := by omega
  have ha : edges (law n) ≤ 2^b := (hs.1.trans hs.2.1).trans (by simpa using hsize)
  have h0 : ((0:ℕ):ℝ) ≤ 3*Real.log n := by
    rw [Nat.cast_zero]
    exact (Nat.cast_nonneg b).trans hb3
  have hyp := trivial_main (n := n) (law n) (r := 0) hw ha hC h2 hb3 hb3 h0
  refine ⟨hr, hs, b, b, 0, trivialMachine (law n).B (law n).L hw b 0, hyp, ?_, ?_, ?_⟩
  · exact fun l hl => trivial_correct (law n).bpos hw ((edges_eq _).le.trans ha) l hl
  · have := hlow b b 0 Unit (Measure.dirac ()) _ hyp
    rwa [integral_dirac, trivial_probes (law n) hw ha] at this
  · have hL : (((law n).L*((law n).L+1)/2 : ℕ) : ℝ) ≤ ((law n).L:ℝ)^2 := by
      have hpos : 1 ≤ (law n).L := by
        have := (law n).dpos
        unfold Params.L
        omega
      have : (law n).L*((law n).L+1)/2 ≤ (law n).L^2 := by
        apply Nat.div_le_of_le_mul
        nlinarith
      exact_mod_cast this
    exact hL.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hs.2.2.2.2.2.1 2)

/-- Theorem 3.1 is not vacuous either. -/
theorem path_tail_assumptions (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Params, SizeBounds ⌈C⌉₊ n p → ∀ u : ℝ,
      ∃ (a w r : ℕ) (M : Machine p.B p.L a w r) (R : Last p.B p.L a w r),
        TailAssumptions C n p u (Measure.dirac ()) (fun _ : Unit => M) (fun _ => R) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [width_eventually 1 le_rfl, hlog.eventually (eventually_ge_atTop 3)]
    with n hb hl p hs u
  obtain ⟨_, b, h2, hb, hsize⟩ := hb
  have hb3 : (b:ℝ) ≤ (Real.log n)^2 := by
    norm_num at hb
    nlinarith
  have hw : 1 ≤ b := by omega
  have ha : edges p ≤ 2^b := (hs.1.trans hs.2.1).trans (by simpa using hsize)
  have h0 : ((0:ℕ):ℝ) ≤ (Real.log n)^2 := by
    rw [Nat.cast_zero]
    positivity
  exact ⟨b, b, 0, _, _, trivial_tail p hw ha hC hb3 hb3 h0 u⟩

end
end ButterflyLB

/-! ## Range parity -/
namespace Audit
open MeasureTheory ModelChecks
open _root_.Filter
noncomputable section

variable {a w r n : ℕ}

/-- Everything that Corollary 1.2 (`main_from_tail`) assumes about a data
structure under the law `e`. -/
structure MainAssumptions (C A : ℝ) (e : Inputs n) {T : Type} [MeasurableSpace T]
    (μ : Measure T) (F : T → Machine a w r) : Prop where
  positive : 1 ≤ w
  addresses : (a:ℝ) ≤ A*Real.log n
  words : (w:ℝ) ≤ A*Real.log n
  registers : (r:ℝ) ≤ A*Real.log n
  probes_integrable : Integrable (fun z => probes e (F z)) μ
  updates_integrable : Integrable (fun z => updates e (F z)) μ
  events_integrable : ∀ u : ℝ, Integrable (fun z => probability e (F z) (totalLast (F z)) u) μ
  exact : ∀ x t j, ∀ᵐ z ∂μ, (ask (F z) (stopped e x t) (e.query j)).1 =
    parity (stopped e x t) (e.query j)
  budget : (∫ z, updates e (F z) ∂μ) ≤ e.m * (w:ℝ)^C

/-- Corollary 1.2 with its assumptions collected in `MainAssumptions`. -/
theorem main_from_tail_restated (C A : ℝ) (hC : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Inputs n,
      (∃ p : RangeParity.Online.Params, RangeParity.Online.Recipe ⌈C⌉₊ n p ∧
        ∃ fit : 32*(p.L+1)*p.N+1 ≤ n, e = flatLaw p fit) ∧
      ∀ (a w r : ℕ) (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine a w r), MainAssumptions C A e μ F →
        c * (Real.log n / Real.log (Real.log n))^2 ≤ ∫ z, probes e (F z) ∂μ := by
  obtain ⟨c, hc, n₀, h⟩ := main_from_tail C A hC
  refine ⟨c, hc, n₀, fun n hn => ?_⟩
  obtain ⟨e, hlaw, he⟩ := h n hn
  refine ⟨e, hlaw, ?_⟩
  intro a w r T _ μ _ F H
  exact he a w r H.positive H.addresses H.words H.registers T μ F H.probes_integrable
    H.updates_integrable H.events_integrable H.exact H.budget

/-- Everything that Corollary A.2 (`flat_tail`) assumes about a data
structure whose last query may abort. -/
structure TailAssumptions (C : ℕ) (e : Inputs n) (u : ℝ) {T : Type} [MeasurableSpace T]
    (μ : Measure T) (F : T → Machine a w r) (S : T → Last a w r) : Prop where
  addresses : (a:ℝ) ≤ (Real.log n)^2
  words : (w:ℝ) ≤ (Real.log n)^2
  registers : (r:ℝ) ≤ (Real.log n)^2
  event_integrable : Integrable (fun z => probability e (F z) (S z) u) μ
  updates_integrable : Integrable (fun z => updates e (F z)) μ
  exact : ∀ x t j, ∀ᵐ z ∂μ, ∀ v : Bool,
    (finish (F z) (S z) (stopped e x t) (e.query j)).1 = some v →
      v = parity (stopped e x t) (e.query j)
  budget : (∫ z, updates e (F z) ∂μ) ≤ e.m * (w:ℝ)^C

/-- Corollary A.2 with its assumptions collected in `TailAssumptions`. -/
theorem flat_tail_restated (C : ℕ) :
    ∃ (nmin : ℕ) (law : ∀ n ≥ nmin, Inputs n),
    (∀ n, ∀ hn : n ≥ nmin, ∃ p : RangeParity.Online.Params, RangeParity.Online.Recipe C n p ∧
      ∃ fit : 32*(p.L+1)*p.N+1 ≤ n, law n hn = flatLaw p fit) ∧
    ∀ ξ : ℝ, 0 < ξ → ∃ c : ℝ, 0 < c ∧ ∃ n₀ ≥ nmin, ∀ n ≥ n₀, ∀ hn : n ≥ nmin,
      ∀ (a w r : ℕ) (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine a w r) (S : T → Last a w r),
        TailAssumptions C (law n hn) (c * (Real.log n / Real.log (Real.log n))^2) μ F S →
        (∫ z, probability (law n hn) (F z) (S z)
          (c * (Real.log n / Real.log (Real.log n))^2) ∂μ) < ξ := by
  obtain ⟨nmin, law, hlaw, h⟩ := flat_tail C
  refine ⟨nmin, law, hlaw, fun ξ hξ => ?_⟩
  obtain ⟨c, hc, n₀, hn₀, hb⟩ := h ξ hξ
  refine ⟨c, hc, n₀, hn₀, fun n hn hmin => ?_⟩
  intro a w r T _ μ _ F S H
  exact hb n hn hmin a w r H.addresses H.words H.registers T μ F S H.event_integrable
    H.updates_integrable H.exact H.budget

/-- One write for each insertion meets the budget of Corollaries 1.2 and A.2. -/
private theorem witness_updates (e : Inputs n) (M : Machine a w r)
    (h : ∀ l : List Point, l.Nodup → (∀ p ∈ l, inside n p) → cost M l = l.length) :
    updates e M = e.m := by
  have hc : (fun x : e.X => (cost M (e.points x) : ℝ)) = fun _ => (e.m:ℝ) := by
    funext x
    rw [h _ (e.legal x).1 (e.legal x).2, e.length]
  haveI := e.xn
  rw [updates, hc, ButterflyLB.uniform_const]

/-- Corollary 1.2 is not vacuous: for large n and every law on distinct
insertions, one deterministic data structure meets all its assumptions. -/
theorem assumptions_met (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ e : Inputs n, ∃ (a w r : ℕ) (M : Machine a w r),
      MainAssumptions C 5 e (Measure.dirac ()) (fun _ : Unit => M) := by
  filter_upwards [width_eventually 2 (by norm_num)] with n hb e
  obtain ⟨_, b, h2, hb, hsize⟩ := hb
  have hb5 : (b:ℝ) ≤ 5*Real.log n := by
    norm_num at hb
    exact hb
  have hw : 1 ≤ b := by omega
  obtain ⟨M, hM⟩ := witness n b b 0 (by rwa [← sq]) hw
  refine ⟨b, b, 0, M, ?_⟩
  exact {
    positive := hw
    addresses := hb5
    words := hb5
    registers := by
      rw [Nat.cast_zero]
      exact (Nat.cast_nonneg b).trans hb5
    probes_integrable := integrable_const _
    updates_integrable := integrable_const _
    events_integrable := fun _ => integrable_const _
    exact := fun x t j => .of_forall fun _ =>
      (hM (stopped e x t) ((e.legal x).1.sublist (List.take_sublist _ _))
        (fun p hp => (e.legal x).2 p (List.mem_of_mem_take hp))).2 (e.query j)
    budget := by
      rw [integral_dirac, witness_updates e M fun l hd hl => (hM l hd hl).1]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hw) (by linarith)) }

/-- Corollary A.2 is not vacuous either. -/
theorem tail_assumptions_met (C : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (e : Inputs n) (u : ℝ),
      ∃ (a w r : ℕ) (M : Machine a w r) (R : Last a w r),
        TailAssumptions C e u (Measure.dirac ()) (fun _ : Unit => M) (fun _ => R) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [width_eventually 2 (by norm_num), hlog.eventually (eventually_ge_atTop 5)]
    with n hb hl e u
  obtain ⟨_, b, h2, hb, hsize⟩ := hb
  have hb5 : (b:ℝ) ≤ (Real.log n)^2 := by
    norm_num at hb
    nlinarith
  have hw : 1 ≤ b := by omega
  obtain ⟨M, hM⟩ := witness n b b 0 (by rwa [← sq]) hw
  refine ⟨b, b, 0, M, totalLast M, ?_⟩
  exact {
    addresses := hb5
    words := hb5
    registers := by
      rw [Nat.cast_zero]
      positivity
    event_integrable := integrable_const _
    updates_integrable := integrable_const _
    exact := fun x t j => .of_forall fun _ v hv => by
      rw [(total_spec M _ _).1,
        (hM (stopped e x t) ((e.legal x).1.sublist (List.take_sublist _ _))
          (fun p hp => (e.legal x).2 p (List.mem_of_mem_take hp))).2 (e.query j)] at hv
      exact (Option.some.inj hv).symm
    budget := by
      rw [integral_dirac, witness_updates e M fun l hd hl => (hM l hd hl).1]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (one_le_pow₀ (by exact_mod_cast hw)) }

end
end Audit

/-! ## Rectangle stabbing -/
namespace StabbingLB
open RangeParity.Replay MeasureTheory ModelChecks
open Audit (Point Word Mem Snapshot inside eval uniform)
open _root_.Filter
open scoped Classical
noncomputable section

variable {a w r n : ℕ}

/-- Everything that Corollary 1.3(i) (`stabbing`) assumes about a data
structure under the law `e`. -/
structure Assumptions (C A : ℝ) (e : Inputs n) {T : Type} [MeasurableSpace T]
    (μ : Measure T) (F : T → Machine a w r) : Prop where
  positive : 1 ≤ w
  addresses : (a:ℝ) ≤ A*Real.log n
  words : (w:ℝ) ≤ A*Real.log n
  registers : (r:ℝ) ≤ A*Real.log n
  probes_integrable : Integrable (fun z => probes e (F z)) μ
  updates_integrable : Integrable (fun z => updates e (F z)) μ
  events_integrable : ∀ u : ℝ, Integrable (fun z => fast e (F z) u) μ
  exact : ∀ x t j, ∀ᵐ z ∂μ, (ask (F z) (stopped e x t) (e.query j)).1 =
    parity (stopped e x t) (e.query j)
  budget : (∫ z, updates e (F z) ∂μ) ≤ e.m * (w:ℝ)^C

/-- Corollary 1.3(i) with its assumptions collected in `Assumptions`. -/
theorem stabbing_restated (C A : ℝ) (hC : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Inputs n,
      ∀ (a w r : ℕ) (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine a w r), Assumptions C A e μ F →
        c * (Real.log n / Real.log (Real.log n))^2 ≤ ∫ z, probes e (F z) ∂μ := by
  obtain ⟨c, hc, n₀, h⟩ := stabbing C A hC
  refine ⟨c, hc, n₀, fun n hn => ?_⟩
  obtain ⟨e, he⟩ := h n hn
  refine ⟨e, ?_⟩
  intro a w r T _ μ _ F H
  exact he a w r H.positive H.addresses H.words H.registers T μ F H.probes_integrable
    H.updates_integrable H.events_integrable H.exact H.budget

/-- The position of a rectangle, from its four coordinates in base n. -/
def index (n : ℕ) (R : Rectangle) : ℕ :=
  (((R.lo.1-1)*n + (R.lo.2-1))*n + (R.hi.1-1))*n + (R.hi.2-1)

theorem index_lt {R : Rectangle} (h : valid n R) : index n R < n^4 := by
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, _, _⟩ := h
  have key : ∀ {q s M : ℕ}, q < M → s < n → q*n + s < M*n := by
    intro q s M hq hs
    calc
      _ < q*n + n := Nat.add_lt_add_left hs _
      _ = (q+1)*n := (Nat.succ_mul _ _).symm
      _ ≤ M*n := Nat.mul_le_mul_right _ hq
  have := key (key (key (show R.lo.1-1 < n by omega) (show R.lo.2-1 < n by omega))
    (show R.hi.1-1 < n by omega)) (show R.hi.2-1 < n by omega)
  calc
    _ < n*n*n*n := this
    _ = n^4 := by ring

theorem index_inj {R R' : Rectangle} (h : valid n R) (h' : valid n R')
    (he : index n R = index n R') : R = R' := by
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, _, _⟩ := h
  obtain ⟨⟨k1, k2, k3, k4⟩, ⟨k5, k6, k7, k8⟩, _, _⟩ := h'
  obtain ⟨e1, e2⟩ := digits_unique (show R.hi.2-1 < n by omega) (show R'.hi.2-1 < n by omega) he
  obtain ⟨e3, e4⟩ := digits_unique (show R.hi.1-1 < n by omega) (show R'.hi.1-1 < n by omega) e1
  obtain ⟨e5, e6⟩ := digits_unique (show R.lo.2-1 < n by omega) (show R'.lo.2-1 < n by omega) e3
  obtain ⟨⟨x, y⟩, ⟨x', y'⟩⟩ := R
  obtain ⟨⟨u, v⟩, ⟨u', v'⟩⟩ := R'
  simp only [Rectangle.mk.injEq, Prod.mk.injEq] at *
  omega

def cell (a n : ℕ) (R : Rectangle) : Word a :=
  if h : index n R < 2^a then ⟨index n R, h⟩ else 0

theorem cell_inj (ha : n^4 ≤ 2^a) {R R' : Rectangle} (h : valid n R) (h' : valid n R')
    (he : cell a n R = cell a n R') : R = R' := by
  rw [cell, cell, dif_pos ((index_lt h).trans_le ha), dif_pos ((index_lt h').trans_le ha)] at he
  exact index_inj h h' (congrArg Fin.val he)

/-- All legal rectangles. -/
def rectangles (n : ℕ) : Finset Rectangle :=
  ((Audit.Direct.grid n ×ˢ Audit.Direct.grid n).image fun z => ⟨z.1, z.2⟩).filter (valid n)

theorem mem_rectangles (R : Rectangle) : R ∈ rectangles n ↔ valid n R := by
  simp only [rectangles, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Audit.Direct.grid_mem, and_iff_right_iff_imp]
  intro h
  exact ⟨(R.lo, R.hi), ⟨h.1, h.2.1⟩, rfl⟩

/-- The rectangles that contain q and are marked in memory. -/
def marked (a n : ℕ) (q : Point) (m : Mem a w) : Finset Rectangle :=
  (rectangles n).filter fun R => contains R q = true ∧ (m (cell a n R)).val = 1

/-- One cell for each rectangle. An insertion writes one cell, and a query
reads the whole memory. -/
def direct (n : ℕ) (hw : 1 ≤ w) (a r : ℕ) : Machine a w r where
  initial _ := 0
  register := 0
  insert s R := .write (cell a n R) (ButterflyLB.bitWord hw true) (.halt s)
  query _ q := scan Finset.univ.toList fun m => decide ((marked a n q m).card % 2 = 1)

theorem direct_run (hw : 1 ≤ w) (ha : n^4 ≤ 2^a) (l : List Rectangle)
    (hl : ∀ R ∈ l, valid n R) :
    (run (direct n hw a r) l).2.2 = l.length ∧
    ∀ R, valid n R → (((run (direct n hw a r) l).1 (cell a n R)).val = 1 ↔ R ∈ l) := by
  induction l using List.reverseRecOn with
  | nil => simp [run, direct]
  | append_singleton l R ih =>
    obtain ⟨hc, hm⟩ := ih fun S hS => hl S (List.mem_append_left _ hS)
    have hR := hl R (by simp)
    have hs : run (direct n hw a r) (l ++ [R]) =
        step (direct n hw a r) (run (direct n hw a r) l) R := by
      simp only [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · rw [hs, List.length_append, List.length_singleton, ← hc]
      rfl
    · intro S hS
      rw [hs]
      change ((if cell a n S = cell a n R then ButterflyLB.bitWord hw true
        else (run (direct n hw a r) l).1 (cell a n S))).val = 1 ↔ S ∈ l ++ [R]
      by_cases h : S = R
      · subst h
        simp [ButterflyLB.bitWord]
      · rw [if_neg fun he => h (cell_inj ha hS hR he), hm S hS]
        simp [h]

/-- The direct data structure is correct on distinct legal rectangles. -/
theorem direct_correct (hw : 1 ≤ w) (ha : n^4 ≤ 2^a) (l : List Rectangle) (hd : l.Nodup)
    (hl : ∀ R ∈ l, valid n R) (q : Point) :
    ask (direct n hw a r) l q = (parity l q, 2^a) := by
  have hm := (direct_run (r := r) hw ha l hl).2
  have hset : marked a n q (run (direct n hw a r) l).1 =
      (l.filter fun R => contains R q).toFinset := by
    ext R
    simp only [marked, Finset.mem_filter, mem_rectangles, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨hR, hc, hv⟩
      exact ⟨(hm R hR).mp hv, hc⟩
    · rintro ⟨hR, hc⟩
      exact ⟨hl R hR, hc, (hm R (hl R hR)).mpr hR⟩
  change (eval (scan Finset.univ.toList fun m : Mem a w =>
    decide ((marked a n q m).card % 2 = 1)) (run (direct n hw a r) l).1).2 = _
  rw [scan_spec]
  simp only [Finset.mem_toList, Finset.mem_univ, if_true, Finset.length_toList,
    Finset.card_univ, Audit.Word, Fintype.card_fin]
  rw [hset, List.toFinset_card_of_nodup (hd.filter _)]
  rfl

/-- Corollary 1.3(i) is not vacuous: for large n and every law on distinct
rectangles, one deterministic data structure meets all its assumptions. -/
theorem assumptions_met (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ e : Inputs n, ∃ (a w r : ℕ) (M : Machine a w r),
      Assumptions C 9 e (Measure.dirac ()) (fun _ : Unit => M) := by
  filter_upwards [width_eventually 4 (by norm_num)] with n hb e
  obtain ⟨_, b, h2, hb, ha⟩ := hb
  have hb9 : (b:ℝ) ≤ 9*Real.log n := by
    norm_num at hb
    exact hb
  have hw : 1 ≤ b := by omega
  refine ⟨b, b, 0, direct n hw b 0, ?_⟩
  exact {
    positive := hw
    addresses := hb9
    words := hb9
    registers := by
      rw [Nat.cast_zero]
      exact (Nat.cast_nonneg b).trans hb9
    probes_integrable := integrable_const _
    updates_integrable := integrable_const _
    events_integrable := fun _ => integrable_const _
    exact := fun x t j => .of_forall fun _ => congrArg Prod.fst
      (direct_correct hw ha (stopped e x t) ((e.legal x).1.sublist (List.take_sublist _ _))
        (fun R hR => (e.legal x).2 R (List.mem_of_mem_take hR)) (e.query j))
    budget := by
      have h : (fun x : e.X => ((run (direct n hw b 0) (e.rectangles x)).2.2 : ℝ)) =
          fun _ => (e.m:ℝ) := by
        funext x
        rw [(direct_run hw ha _ (e.legal x).2).1, e.length]
      haveI := e.xn
      rw [integral_dirac, updates, h, ButterflyLB.uniform_const]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast hw) (by linarith)) }

end
end StabbingLB

/-! ## Range selection and range median -/
namespace SelectionLB
open RangeParity Replay MeasureTheory ModelChecks
open _root_.Filter
open scoped Classical
noncomputable section

variable {a w r n : ℕ}

/-- Every legal rank occurs: some entry of the interval has rank k. -/
theorem exists_rank (A : ℕ → ℕ) {i j k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ j-i) :
    ∃ t, IsRank A i j k t := by
  let I := Finset.Ico i j
  let S := I.filter fun t => k ≤ (I.filter fun b => A b ≤ A t).card
  have hI : I.Nonempty := Finset.nonempty_Ico.mpr (by omega)
  have hS : S.Nonempty := by
    obtain ⟨t, ht, hmax⟩ := I.exists_max_image A hI
    refine ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩⟩
    rw [Finset.filter_true_of_mem hmax, Nat.card_Ico]
    exact hk
  obtain ⟨t, ht, hmin⟩ := S.exists_min_image A hS
  obtain ⟨htI, htk⟩ := Finset.mem_filter.mp ht
  refine ⟨t, (Finset.mem_Ico.mp htI).1, (Finset.mem_Ico.mp htI).2, ?_, htk⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hB : (I.filter fun b => A b < A t).Nonempty := Finset.card_pos.mp (h1.trans hlt)
  obtain ⟨u, hu, hmax⟩ := (I.filter fun b => A b < A t).exists_max_image A hB
  obtain ⟨huI, hut⟩ := Finset.mem_filter.mp hu
  have huS : u ∈ S := by
    refine Finset.mem_filter.mpr ⟨huI, hlt.trans (Finset.card_le_card ?_)⟩
    intro b hb
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, hmax b hb⟩
  exact absurd (hmin u huS) (not_le.mpr hut)

/-- The rank of an entry depends only on the entries of the interval. -/
theorem isRank_congr {A A' : ℕ → ℕ} {i j : ℕ} (h : ∀ t, i ≤ t → t < j → A t = A' t)
    (k t : ℕ) : IsRank A i j k t ↔ IsRank A' i j k t := by
  unfold IsRank
  refine and_congr_right fun hi => and_congr_right fun hj => ?_
  have ht := h t hi hj
  have h1 : (Finset.Ico i j).filter (fun b => A b < A t) =
      (Finset.Ico i j).filter (fun b => A' b < A' t) := by
    apply Finset.filter_congr
    intro b hb
    rw [ht, h b (Finset.mem_Ico.mp hb).1 (Finset.mem_Ico.mp hb).2]
  have h2 : (Finset.Ico i j).filter (fun b => A b ≤ A t) =
      (Finset.Ico i j).filter (fun b => A' b ≤ A' t) := by
    apply Finset.filter_congr
    intro b hb
    rw [ht, h b (Finset.mem_Ico.mp hb).1 (Finset.mem_Ico.mp hb).2]
  rw [h1, h2]

/-- A number stored in a word, or as an address. -/
def number (b v : ℕ) : Audit.Word b := if h : v < 2^b then ⟨v, h⟩ else 0

theorem number_val {b v : ℕ} (h : v < 2^b) : (number b v).val = v := by
  rw [number, dif_pos h]

theorem number_inj {b u v : ℕ} (hu : u < 2^b) (hv : v < 2^b)
    (h : number b u = number b v) : u = v := by
  rw [← number_val hu, ← number_val hv, h]

/-- One cell for each entry. A write costs one probe. A query reads its
interval and returns an index of the required rank. -/
def direct (a w r : ℕ) : IndexMachine a w r where
  initial _ := 0
  register := 0
  write s i v := .write (number a i) (number w v) (.halt s)
  query _ i j k := scan ((List.range' i (j-i)).map (number a)) fun m =>
    if h : ∃ t, IsRank (fun t => (m (number a t)).val) i j k t then h.choose else 0

theorem direct_run (ha : n ≤ 2^a) (hw : n < 2^w) (l : List Audit.Point) (hl : Legal n l) :
    (run (toParity (direct a w r)) l).2.2 = l.length ∧
    ∀ t < n, ((run (toParity (direct a w r)) l).1 (number a t)).val = applyWrites l t := by
  induction l using List.reverseRecOn with
  | nil => simp [run, toParity, direct, applyWrites]
  | append_singleton l p ih =>
    obtain ⟨hc, hm⟩ := ih fun q hq => hl q (List.mem_append_left _ hq)
    obtain ⟨hp1, hp2⟩ := hl p (by simp)
    constructor
    · rw [run_snoc, List.length_append, List.length_singleton, ← hc]
      rfl
    · intro t ht
      rw [run_snoc]
      have hap : applyWrites (l ++ [p]) = put (applyWrites l) p.1 p.2 := by
        simp only [applyWrites, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hap]
      change ((if number a t = number a p.1 then number w p.2
        else (run (toParity (direct a w r)) l).1 (number a t))).val =
          if t = p.1 then p.2 else applyWrites l t
      by_cases h : t = p.1
      · rw [if_pos h, if_pos (congrArg _ h), number_val (hp2.trans_lt hw)]
      · rw [if_neg h, if_neg fun he => h (number_inj (ht.trans_le ha) (hp1.trans_le ha) he),
          hm t ht]

/-- The direct data structure returns an index of the required rank and
reads only the entries of the interval. -/
theorem direct_correct (ha : n ≤ 2^a) (hw : n < 2^w) (l : List Audit.Point) (hl : Legal n l)
    {i j k : ℕ} (hj : j ≤ n) (h1 : 1 ≤ k) (hk : k ≤ j-i) :
    IsRank (applyWrites l) i j k (indexAsk (direct a w r) l i j k).1 ∧
    (indexAsk (direct a w r) l i j k).2 = j-i := by
  have hm := (direct_run (r := r) ha hw l hl).2
  let m := (run (toParity (direct a w r)) l).1
  let is := (List.range' i (j-i)).map (number a)
  let m' : Audit.Mem a w := fun c => if c ∈ is then m c else 0
  have hq : indexAsk (direct a w r) l i j k =
      (if h : ∃ t, IsRank (fun t => (m' (number a t)).val) i j k t then h.choose else 0,
        is.length) :=
    scan_spec is (fun m : Audit.Mem a w =>
      if h : ∃ t, IsRank (fun t => (m (number a t)).val) i j k t then h.choose else 0) m
  have hagree : ∀ t, i ≤ t → t < j → (m' (number a t)).val = applyWrites l t := by
    intro t hi hj'
    have hin : number a t ∈ is :=
      List.mem_map_of_mem (List.mem_range'_1.mpr ⟨hi, by omega⟩)
    change ((if number a t ∈ is then m (number a t) else 0)).val = _
    rw [if_pos hin]
    exact hm t (hj'.trans_le hj)
  have hex : ∃ t, IsRank (fun t => (m' (number a t)).val) i j k t := exists_rank _ h1 hk
  rw [hq]
  constructor
  · rw [dif_pos hex]
    exact (isRank_congr hagree k _).mp hex.choose_spec
  · simp [is]

/-- Corollaries 1.3(ii) and (iii) are not vacuous. For large n one
deterministic data structure meets the guarantee, both for the full index and
for its parity. Updates cost one probe and queries at most n. -/
theorem guarantees_met (med : Bool) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ (a w r : ℕ) (M : IndexMachine a w r),
      2 ≤ w ∧ (a:ℝ) ≤ 5*Real.log n ∧ (w:ℝ) ≤ 5*Real.log n ∧ (r:ℝ) ≤ 5*Real.log n ∧
      IndexGuarantee n med C n (Measure.dirac ()) (fun _ : Unit => M) ∧
      Guarantee n med C n (Measure.dirac ()) (fun _ : Unit => toParity M) := by
  filter_upwards [width_eventually 2 (by norm_num)] with n hb
  obtain ⟨hn, b, h2, hb, hsize⟩ := hb
  have hb5 : (b:ℝ) ≤ 5*Real.log n := by
    norm_num at hb
    exact hb
  have hlt : n < 2^b := by nlinarith
  have g : IndexGuarantee n med C n (Measure.dirac ())
      (fun _ : Unit => direct b b 0) := by
    intro l hl
    refine ⟨integrable_const _, ?_, ?_⟩
    · rw [integral_dirac, work, (direct_run hlt.le hlt l hl).1]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ b)) (by linarith))
    · intro i j k hv
      obtain ⟨hij, hj, h1, hk, _, _⟩ := hv
      obtain ⟨hr, hc⟩ := direct_correct (r := 0) hlt.le hlt l hl hj h1 hk
      refine ⟨integrable_const _, ?_, .of_forall fun _ => hr⟩
      rw [integral_dirac, hc]
      exact_mod_cast (Nat.sub_le j i).trans hj
  refine ⟨b, b, 0, direct b b 0, h2, hb5, hb5, ?_, g, parity_guarantee g⟩
  rw [Nat.cast_zero]
  exact (Nat.cast_nonneg b).trans hb5

/-- Both kinds of query exist. -/
theorem valid_query (med : Bool) (hn : 1 ≤ n) : Valid n med 0 1 1 := by
  refine ⟨by norm_num, hn, le_rfl, by norm_num, fun _ => by norm_num, fun _ => rfl⟩

end
end SelectionLB

namespace SelectionLB
open Finset

/-- Two entries of the same rank have the same value. -/
theorem isRank_unique {A : ℕ → ℕ} {i j k t t' : ℕ} (h : IsRank A i j k t)
    (h' : IsRank A i j k t') : A t = A t' := by
  have key : ∀ {x y : ℕ}, IsRank A i j k x → IsRank A i j k y → ¬ A x < A y := by
    intro x y hx hy hlt
    have hsub : (Ico i j).filter (fun b => A b ≤ A x) ⊆ (Ico i j).filter (fun b => A b < A y) := by
      intro b hb
      obtain ⟨h1, h2⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨h1, h2.trans_lt hlt⟩
    exact absurd (hx.2.2.2.trans (card_le_card hsub)) (not_le.mpr hy.2.2.1)
  exact le_antisymm (not_lt.mp (key h' h)) (not_lt.mp (key h h'))

/-- `IsRank` describes the k-th smallest entry. If the positions of the
interval are listed as e 0, e 1, ... with nondecreasing values, then the
indices of rank k are those holding the value at position k-1 of this list. -/
theorem isRank_iff {A : ℕ → ℕ} {i j k : ℕ} (e : Fin (j-i) → ℕ) (he : Function.Injective e)
    (hin : ∀ x, i ≤ e x ∧ e x < j) (hmono : ∀ x y, x ≤ y → A (e x) ≤ A (e y))
    (h1 : 1 ≤ k) (hk : k ≤ j-i) (t : ℕ) :
    IsRank A i j k t ↔ i ≤ t ∧ t < j ∧ A t = A (e ⟨k-1, by omega⟩) := by
  let x : Fin (j-i) := ⟨k-1, by omega⟩
  have himage : (univ : Finset (Fin (j-i))).image e = Ico i j := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨y, _, rfl⟩ := mem_image.mp hb
      exact mem_Ico.mpr (hin y)
    · rw [card_image_of_injective _ he, card_univ, Fintype.card_fin, Nat.card_Ico]
  have hx : IsRank A i j k (e x) := by
    refine ⟨(hin x).1, (hin x).2, ?_, ?_⟩
    · have hsub : (Ico i j).filter (fun b => A b < A (e x)) ⊆ (Iio x).image e := by
        intro b hb
        obtain ⟨hb, hlt⟩ := mem_filter.mp hb
        rw [← himage] at hb
        obtain ⟨y, _, rfl⟩ := mem_image.mp hb
        refine mem_image_of_mem e (mem_Iio.mpr ?_)
        by_contra hxy
        exact absurd (hmono x y (not_lt.mp hxy)) (not_le.mpr hlt)
      refine (card_le_card hsub).trans_lt (card_image_le.trans_lt ?_)
      rw [Fin.card_Iio]
      change k-1 < k
      omega
    · have hsub : (Iic x).image e ⊆ (Ico i j).filter (fun b => A b ≤ A (e x)) := by
        intro b hb
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
        exact mem_filter.mpr ⟨mem_Ico.mpr (hin y), hmono y x (mem_Iic.mp hy)⟩
      refine le_trans ?_ (card_le_card hsub)
      rw [card_image_of_injective _ he, Fin.card_Iic]
      change k ≤ k-1+1
      omega
  constructor
  · intro h
    exact ⟨h.1, h.2.1, isRank_unique h hx⟩
  · rintro ⟨hi, hj, hv⟩
    unfold IsRank
    rw [hv]
    exact ⟨hi, hj, hx.2.2⟩

end SelectionLB

#print axioms ButterflyLB.answer_eq_labels
#print axioms SelectionLB.isRank_iff
#print axioms ButterflyLB.path_main_restated
#print axioms ButterflyLB.path_main_tight
#print axioms ButterflyLB.path_tail_restated
#print axioms ButterflyLB.path_tail_assumptions
#print axioms Audit.main_from_tail_restated
#print axioms Audit.assumptions_met
#print axioms Audit.flat_tail_restated
#print axioms Audit.tail_assumptions_met
#print axioms StabbingLB.stabbing_restated
#print axioms StabbingLB.assumptions_met
#print axioms SelectionLB.guarantees_met
