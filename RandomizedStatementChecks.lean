import StatementChecks
import BoundedErrorChecks

/-!
# Checks of the bounded-error statements

This file proves no new lower bound. It does for the bounded-error theorems
what `StatementChecks.lean` does for the zero-error ones. The numbers are
those of the paper.

* `ButterflyLB.path_bounded_error_tight`: the assumptions of Theorem 1.1 can
  be met, and its bound is tight.
* `ButterflyLB.path_third_tail_real`, `Audit.flat_bounded_error_real` and
  `Audit.flat_third_tail_real`: Theorem 3.1 and Corollaries 1.2 and A.2 for
  a real update exponent C, as printed.
* `ButterflyLB.bounded_tail_met`, `Audit.bounded_met` and
  `Audit.bounded_tail_met`: the assumptions of these three can be met.
* `MainAssumptions.bounded`: a data structure without errors meets the
  assumptions of the bounded-error theorems. So Theorem 1.1 and Corollary 1.2
  contain their zero-error versions.
* `lastAccuracy_total`: for a query that always answers, the two definitions
  of the success probability agree.
* `ButterflyLB.average_success`: success with probability s on every fixed
  input implies average success at least s.
* `PaperButterfly.protocolAbs`: equation (1) of Lemma 2.1 as printed.
* `PaperButterfly.signed_batch`: Lemma 6.1 as printed.
* `Frame.signed_cancellation`, `Frame.signed_weight` and
  `Frame.signed_corollary`: Lemmas 5.1 and 5.2 and Corollary 5.3 as printed,
  with the individual test. In the corollary, the overflow bound of Lemma 4.1
  and the size conditions on W are explicit hypotheses.

Assumptions are collected in structures such as `BoundedMain`.
-/

namespace ButterflyLB
open RangeParity Geometry Online ExposureDigits Replay MeasureTheory ModelChecks
open _root_.Filter
noncomputable section

variable {a w r n : ℕ} (p : Params)

/-! ## The success probability -/

/-- A data structure that is right on every input has success probability one. -/
theorem successRate_exact (M : Machine p.B p.L a w r)
    (h : ∀ X t q, (ask M (p.deposits X t) q).1 = answer (p.deposits X t) q) :
    successRate p M = 1 := by
  have he : (fun z : (p.Table × p.Mark) × p.Coord =>
      if (ask M (p.deposits z.1.1 z.1.2) z.2).1 = answer (p.deposits z.1.1 z.1.2) z.2
        then (1:ℝ) else 0) = fun _ => 1 := by
    funext z
    rw [if_pos (h _ _ _)]
  rw [successRate, he, uniform_const]

/-- For a query that always answers, both definitions of success agree. -/
theorem lastAccuracy_total (M : Machine p.B p.L a w r) :
    lastAccuracy p M (total M) = successRate p M := by
  refine Eq.trans ?_ (Batching.joint_mean (fun z : (p.Table × p.Mark) × p.Coord =>
    if (ask M (p.deposits z.1.1 z.1.2) z.2).1 = answer (p.deposits z.1.1 z.1.2) z.2
      then (1:ℝ) else 0)).symm
  apply congrArg Audit.uniform
  funext z
  apply congrArg Audit.uniform
  funext q
  simp only [total_reply, Option.some.injEq]

/-- The chance over the tape of a correct return on one fixed input. -/
def inputSuccess {T : Type} [MeasurableSpace T] (μ : Measure T)
    (F : T → Machine p.B p.L a w r) (R : T → Last p.B p.L a w r)
    (X : p.Table) (t : p.Mark) (q : p.Coord) : ℝ :=
  ∫ z, (if (finish (F z) (R z) (p.deposits X t) q).1 = some (answer (p.deposits X t) q)
    then (1:ℝ) else 0) ∂μ

/-- Success at least s on every fixed input implies average success at least s. -/
theorem average_success {T : Type} [MeasurableSpace T] (μ : Measure T)
    (F : T → Machine p.B p.L a w r) (R : T → Last p.B p.L a w r) (s : ℝ)
    (hi : ∀ X t q, Integrable (fun z => if (finish (F z) (R z) (p.deposits X t) q).1 =
      some (answer (p.deposits X t) q) then (1:ℝ) else 0) μ)
    (h : ∀ X t q, s ≤ inputSuccess p μ F R X t q) :
    s ≤ ∫ z, lastAccuracy p (F z) (R z) ∂μ := by
  have he : (∫ z, lastAccuracy p (F z) (R z) ∂μ) =
      Audit.uniform fun x : p.Table × p.Mark => Audit.uniform fun q : p.Coord =>
        inputSuccess p μ F R x.1 x.2 q := by
    unfold lastAccuracy Audit.uniform inputSuccess
    rw [integral_const_mul, integral_finset_sum]
    · congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [integral_const_mul, integral_finset_sum]
      exact fun q _ => hi _ _ _
    · exact fun x _ => (integrable_finset_sum _ fun q _ => hi _ _ _).const_mul _
  rw [he, ← uniform_const (X := p.Table × p.Mark) s]
  refine Moment.mean_mono fun x => ?_
  rw [← uniform_const (X := p.Coord) s]
  exact Moment.mean_mono fun q => h x.1 x.2 q

/-! ## Theorem 1.1 -/

/-- Everything that Theorem 1.1 (`path_bounded_error_real`) assumes about a
data structure with word, address and register lengths at most A ln n. -/
structure BoundedMain (C A : ℝ) (n : ℕ) (p : Params) {a w r : ℕ} {T : Type}
    [MeasurableSpace T] (μ : Measure T) (F : T → Machine p.B p.L a w r) : Prop where
  positive : 1 ≤ w
  addresses : (a:ℝ) ≤ A*Real.log n
  words : (w:ℝ) ≤ A*Real.log n
  registers : (r:ℝ) ≤ A*Real.log n
  probes_integrable : Integrable (fun z => probes p (F z)) μ
  updates_integrable : Integrable (fun z => updates p (F z)) μ
  success_integrable : Integrable (fun z => successRate p (F z)) μ
  success : (2:ℝ)/3 ≤ ∫ z, successRate p (F z) ∂μ
  budget : (∫ z, updates p (F z) ∂μ) ≤ 2*(p.N:ℝ)*p.L*(w:ℝ)^C

/-- Theorem 1.1 with its assumptions collected in `BoundedMain`. -/
theorem path_bounded_error_restated (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ law : ℕ → Params, ∀ A : ℝ, ∀ᶠ n : ℕ in atTop,
      Recipe ⌈C⌉₊ n (law n) ∧ SizeBounds ⌈C⌉₊ n (law n) ∧
      ∀ (a w r : ℕ) (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine (law n).B (law n).L a w r), BoundedMain C A n (law n) μ F →
        c * (Real.log n / Real.log (Real.log n))^2 ≤ ∫ z, probes (law n) (F z) ∂μ := by
  obtain ⟨c, hc, law, h⟩ := path_bounded_error_real C
  refine ⟨c, hc, law, fun A => ?_⟩
  filter_upwards [h A] with n hn
  obtain ⟨hr, hs, _, hb⟩ := hn
  refine ⟨hr, hs, ?_⟩
  intro a w r T _ μ _ F H
  exact hb a w r H.positive H.addresses H.words H.registers T μ F H.probes_integrable
    H.updates_integrable H.success_integrable H.success H.budget

/-- A data structure that meets the assumptions of the zero-error version of
Theorem 1.1 also meets the assumptions of the bounded-error version. -/
theorem MainAssumptions.bounded {C A : ℝ} {p : Params} {T : Type} [MeasurableSpace T]
    {μ : Measure T} [IsProbabilityMeasure μ] {F : T → Machine p.B p.L a w r}
    (H : MainAssumptions C A n p μ F) : BoundedMain C A n p μ F := by
  have h1 : (fun z => successRate p (F z)) =ᵐ[μ] fun _ => (1:ℝ) := by
    have h : ∀ᵐ z ∂μ, ∀ X t q, (ask (F z) (p.deposits X t) q).1 = answer (p.deposits X t) q :=
      ae_all_iff.mpr fun X => ae_all_iff.mpr fun t => ae_all_iff.mpr fun q => H.exact X t q
    filter_upwards [h] with z hz
    exact successRate_exact p (F z) hz
  exact {
    positive := H.positive
    addresses := H.addresses
    words := H.words
    registers := H.registers
    probes_integrable := H.probes_integrable
    updates_integrable := H.updates_integrable
    success_integrable := (integrable_const (1:ℝ)).congr h1.symm
    success := by
      rw [integral_congr_ae h1, integral_const, measureReal_univ_eq_one, one_smul]
      norm_num
    budget := H.budget }

/-- Theorem 1.1 is not vacuous, and its bound is tight. Under the law of the
theorem, one deterministic data structure with lengths at most 3 ln n meets
all assumptions and always answers correctly. An update costs two probes and
a query costs L(L+1)/2 probes. By the theorem this is at least c D^2, and it
is at most D^2, where D = ln n / ln ln n. -/
theorem path_bounded_error_tight (C : ℝ) (hC : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∃ law : ℕ → Params, ∀ᶠ n : ℕ in atTop,
      Recipe ⌈C⌉₊ n (law n) ∧ SizeBounds ⌈C⌉₊ n (law n) ∧
      ∃ (a w r : ℕ) (M : Machine (law n).B (law n).L a w r),
        BoundedMain C 3 n (law n) (Measure.dirac ()) (fun _ : Unit => M) ∧
        successRate (law n) M = 1 ∧
        (∀ l : List Deposit, (∀ e ∈ l, e.Valid (law n).B (law n).L) →
          (run M l).2.2 = 2 * l.length ∧
          ∀ q, ask M l q = (answer l q, (law n).L*((law n).L+1)/2)) ∧
        c * (Real.log n / Real.log (Real.log n))^2 ≤ (((law n).L*((law n).L+1)/2 : ℕ) : ℝ) ∧
        (((law n).L*((law n).L+1)/2 : ℕ) : ℝ) ≤ (Real.log n / Real.log (Real.log n))^2 := by
  obtain ⟨c, hc, law, h⟩ := path_bounded_error_restated C
  obtain ⟨_, _, law', h'⟩ := path_main_tight C hC
  refine ⟨c, hc, law, ?_⟩
  filter_upwards [h 3, h'] with n hn hn'
  obtain ⟨hr, hs, hlow⟩ := hn
  obtain ⟨hr', _, a, w, r, M, hM, hM', _, hup⟩ := hn'
  have he : law' n = law n := recipe_unique hr' hr
  rw [he] at hup
  generalize law' n = p' at he M hM hM'
  subst he
  have hx : ∀ X t q, (ask M ((law n).deposits X t) q).1 = answer ((law n).deposits X t) q :=
    fun X t q => by rw [(hM' _ (deposits_valid _ X t)).2 q]
  refine ⟨hr, hs, a, w, r, M, hM.bounded, successRate_exact _ M hx, hM', ?_, hup⟩
  have hlow' := hlow a w r Unit (Measure.dirac ()) _ hM.bounded
  have hp : probes (law n) M = (((law n).L*((law n).L+1)/2 : ℕ) : ℝ) := by
    have hz : (fun z : ((law n).Table × (law n).Mark) × (law n).Coord =>
        ((ask M ((law n).deposits z.1.1 z.1.2) z.2).2 : ℝ)) =
        fun _ => (((law n).L*((law n).L+1)/2 : ℕ) : ℝ) := by
      funext z
      rw [(hM' _ (deposits_valid _ _ _)).2]
    rw [probes, hz, uniform_const]
  rwa [integral_dirac, hp] at hlow'

/-! ## Theorem 3.1 -/

/-- Everything that Theorem 3.1 assumes about a data structure whose last
query may abort, for a real update exponent C. -/
structure BoundedTail (C : ℝ) (n : ℕ) (p : Params) (u : ℝ) {a w r : ℕ} {T : Type}
    [MeasurableSpace T] (μ : Measure T) (F : T → Machine p.B p.L a w r)
    (R : T → Last p.B p.L a w r) : Prop where
  positive : 1 ≤ w
  addresses : (a:ℝ) ≤ (Real.log n)^2
  words : (w:ℝ) ≤ (Real.log n)^2
  registers : (r:ℝ) ≤ (Real.log n)^2
  event_integrable : Integrable (fun z => slowCorrect p (F z) (R z) u) μ
  success_integrable : Integrable (fun z => lastAccuracy p (F z) (R z)) μ
  updates_integrable : Integrable (fun z => updates p (F z)) μ
  success : (2:ℝ)/3 ≤ ∫ z, lastAccuracy p (F z) (R z) ∂μ
  budget : (∫ z, updates p (F z) ∂μ) ≤ 8*(p.N:ℝ)*p.L*(w:ℝ)^C

/-- Theorem 3.1 for a real update exponent C. -/
theorem path_third_tail_real (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ law : ℕ → Params, ∀ᶠ n : ℕ in atTop,
      Recipe ⌈C⌉₊ n (law n) ∧ SizeBounds ⌈C⌉₊ n (law n) ∧
      ∀ (a w r : ℕ) (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine (law n).B (law n).L a w r) (R : T → Last (law n).B (law n).L a w r),
        BoundedTail C n (law n) (c * (Real.log n / Real.log (Real.log n))^2) μ F R →
        (5:ℝ)/96 < ∫ z, slowCorrect (law n) (F z) (R z)
          (c * (Real.log n / Real.log (Real.log n))^2) ∂μ := by
  obtain ⟨c, hc, law, h⟩ := path_third_tail ⌈C⌉₊
  refine ⟨c, hc, law, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨hr, hs, _, hb⟩ := hn
  refine ⟨hr, hs, ?_⟩
  intro a w r T _ μ _ F R H
  refine hb a w r H.addresses H.words H.registers T μ F R H.event_integrable
    H.success_integrable H.updates_integrable H.success (H.budget.trans ?_)
  have hpow : (w:ℝ)^C ≤ (w:ℝ)^⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast H.positive) (Nat.le_ceil C)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Theorem 3.1 is not vacuous. -/
theorem bounded_tail_met (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ p : Params, SizeBounds ⌈C⌉₊ n p → ∀ u : ℝ,
      ∃ (a w r : ℕ) (M : Machine p.B p.L a w r) (R : Last p.B p.L a w r),
        BoundedTail C n p u (Measure.dirac ()) (fun _ : Unit => M) (fun _ => R) := by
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
  have H := trivial_tail (n := n) p hw ha hC hb3 hb3 h0 u
  have hx : lastAccuracy p (trivialMachine p.B p.L hw b 0)
      (total (trivialMachine p.B p.L hw b 0)) = 1 := by
    rw [lastAccuracy_total]
    refine successRate_exact p _ fun X t q => ?_
    rw [(trivial_correct p.bpos hw ((edges_eq p).le.trans ha) _ (deposits_valid p X t)).2]
  refine ⟨b, b, 0, trivialMachine p.B p.L hw b 0, total (trivialMachine p.B p.L hw b 0), ?_⟩
  exact {
    positive := H.positive
    addresses := H.addresses
    words := H.words
    registers := H.registers
    event_integrable := integrable_const _
    success_integrable := integrable_const _
    updates_integrable := H.updates_integrable
    success := by
      rw [integral_dirac, hx]
      norm_num
    budget := H.budget }

end
end ButterflyLB

/-! ## Range parity -/
namespace Audit
open MeasureTheory ModelChecks
open _root_.Filter
noncomputable section

variable {a w r n : ℕ}

/-- A data structure that is right on every input has success probability one. -/
theorem successRate_exact (e : Inputs n) (M : Machine a w r)
    (h : ∀ x t j, (ask M (stopped e x t) (e.query j)).1 = parity (stopped e x t) (e.query j)) :
    successRate e M = 1 := by
  haveI := e.xn
  haveI := e.sn
  haveI := e.jn
  have he : (fun z : (e.X × e.S) × e.J =>
      if (ask M (stopped e z.1.1 z.1.2) (e.query z.2)).1 =
        parity (stopped e z.1.1 z.1.2) (e.query z.2) then (1:ℝ) else 0) = fun _ => 1 := by
    funext z
    rw [if_pos (h _ _ _)]
  rw [successRate, he, ButterflyLB.uniform_const]

/-- For a query that always answers, both definitions of success agree. -/
theorem lastAccuracy_total (e : Inputs n) (M : Machine a w r) :
    lastAccuracy e M (totalLast M) = successRate e M := by
  refine Eq.trans ?_ (RangeParity.Batching.joint_mean (fun z : (e.X × e.S) × e.J =>
    if (ask M (stopped e z.1.1 z.1.2) (e.query z.2)).1 =
      parity (stopped e z.1.1 z.1.2) (e.query z.2) then (1:ℝ) else 0)).symm
  apply congrArg uniform
  funext z
  apply congrArg uniform
  funext j
  simp only [(total_spec M _ _).1, Option.some.injEq]

/-- Everything that Corollary 1.2 assumes about a data structure under the
law `e`, with lengths at most A ln n and a real update exponent C. -/
structure BoundedMain (C A : ℝ) (e : Inputs n) {T : Type} [MeasurableSpace T]
    (μ : Measure T) (F : T → Machine a w r) : Prop where
  positive : 1 ≤ w
  addresses : (a:ℝ) ≤ A*Real.log n
  words : (w:ℝ) ≤ A*Real.log n
  registers : (r:ℝ) ≤ A*Real.log n
  probes_integrable : Integrable (fun z => probes e (F z)) μ
  updates_integrable : Integrable (fun z => updates e (F z)) μ
  success_integrable : Integrable (fun z => successRate e (F z)) μ
  success : (2:ℝ)/3 ≤ ∫ z, successRate e (F z) ∂μ
  budget : (∫ z, updates e (F z) ∂μ) ≤ e.m * (w:ℝ)^C

/-- Corollary 1.2 for a real update exponent C and lengths at most A ln n. -/
theorem flat_bounded_error_real (C A : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Inputs n,
      (∃ p : RangeParity.Online.Params, RangeParity.Online.Recipe ⌈C⌉₊ n p ∧
        ∃ fit : 32*(p.L+1)*p.N+1 ≤ n, e = flatLaw p fit) ∧
      ∀ (a w r : ℕ) (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine a w r), BoundedMain C A e μ F →
        c * (Real.log n / Real.log (Real.log n))^2 ≤ ∫ z, probes e (F z) ∂μ := by
  obtain ⟨K, hK, n₁, h⟩ := flat_bounded_error ⌈C⌉₊
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₂, h₂⟩ := eventually_atTop.mp (hlog.eventually (eventually_ge_atTop (max 0 A)))
  refine ⟨K⁻¹, by positivity, max n₁ n₂, fun n hn => ?_⟩
  obtain ⟨e, hlaw, he⟩ := h n ((le_max_left _ _).trans hn)
  have hA := h₂ n ((le_max_right _ _).trans hn)
  have hm : A*Real.log n ≤ (Real.log n)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hA)
      ((le_max_left _ _).trans hA)
  refine ⟨e, hlaw, ?_⟩
  intro a w r T _ μ _ F H
  rw [inv_mul_le_iff₀ hK]
  refine he a w r (H.addresses.trans hm) (H.words.trans hm) (H.registers.trans hm) T μ F
    H.probes_integrable H.updates_integrable H.success_integrable H.success (H.budget.trans ?_)
  have hpow : (w:ℝ)^C ≤ (w:ℝ)^⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast H.positive) (Nat.le_ceil C)
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)

/-- A data structure that meets the assumptions of the zero-error version of
Corollary 1.2 also meets the assumptions of the bounded-error version. -/
theorem MainAssumptions.bounded {C A : ℝ} {e : Inputs n} {T : Type} [MeasurableSpace T]
    {μ : Measure T} [IsProbabilityMeasure μ] {F : T → Machine a w r}
    (H : MainAssumptions C A e μ F) : BoundedMain C A e μ F := by
  have h1 : (fun z => successRate e (F z)) =ᵐ[μ] fun _ => (1:ℝ) := by
    have h : ∀ᵐ z ∂μ, ∀ x t j, (ask (F z) (stopped e x t) (e.query j)).1 =
        parity (stopped e x t) (e.query j) :=
      ae_all_iff.mpr fun x => ae_all_iff.mpr fun t => ae_all_iff.mpr fun j => H.exact x t j
    filter_upwards [h] with z hz
    exact successRate_exact e (F z) hz
  exact {
    positive := H.positive
    addresses := H.addresses
    words := H.words
    registers := H.registers
    probes_integrable := H.probes_integrable
    updates_integrable := H.updates_integrable
    success_integrable := (integrable_const (1:ℝ)).congr h1.symm
    success := by
      rw [integral_congr_ae h1, integral_const, measureReal_univ_eq_one, one_smul]
      norm_num
    budget := H.budget }

/-- Corollary 1.2 is not vacuous. -/
theorem bounded_met (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ e : Inputs n, ∃ (a w r : ℕ) (M : Machine a w r),
      BoundedMain C 5 e (Measure.dirac ()) (fun _ : Unit => M) := by
  filter_upwards [assumptions_met C hC] with n h e
  obtain ⟨a, w, r, M, H⟩ := h e
  exact ⟨a, w, r, M, H.bounded⟩

/-- Everything that Corollary A.2 assumes about a data structure whose last
query may abort, for a real update exponent C. -/
structure BoundedTail (C : ℝ) (e : Inputs n) (u : ℝ) {T : Type} [MeasurableSpace T]
    (μ : Measure T) (F : T → Machine a w r) (S : T → Last a w r) : Prop where
  positive : 1 ≤ w
  addresses : (a:ℝ) ≤ (Real.log n)^2
  words : (w:ℝ) ≤ (Real.log n)^2
  registers : (r:ℝ) ≤ (Real.log n)^2
  event_integrable : Integrable (fun z => slowCorrect e (F z) (S z) u) μ
  success_integrable : Integrable (fun z => lastAccuracy e (F z) (S z)) μ
  updates_integrable : Integrable (fun z => updates e (F z)) μ
  success : (2:ℝ)/3 ≤ ∫ z, lastAccuracy e (F z) (S z) ∂μ
  budget : (∫ z, updates e (F z) ∂μ) ≤ e.m * (w:ℝ)^C

/-- Corollary A.2 for a real update exponent C, with its last sentence. -/
theorem flat_third_tail_real (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Inputs n,
      (∃ p : RangeParity.Online.Params, RangeParity.Online.Recipe ⌈C⌉₊ n p ∧
        ∃ fit : 32*(p.L+1)*p.N+1 ≤ n, e = flatLaw p fit) ∧
      ∀ (a w r : ℕ) (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine a w r) (S : T → Last a w r),
        BoundedTail C e (c * (Real.log n / Real.log (Real.log n))^2) μ F S →
        (5:ℝ)/96 < (∫ z, slowCorrect e (F z) (S z)
          (c * (Real.log n / Real.log (Real.log n))^2) ∂μ) ∧
        (Integrable (fun z => initialReads e (F z) (S z)) μ →
          (5/96) * c * (Real.log n / Real.log (Real.log n))^2 ≤
            ∫ z, initialReads e (F z) (S z) ∂μ) := by
  obtain ⟨c, hc, n₀, h⟩ := flat_third_tail ⌈C⌉₊
  refine ⟨c, hc, n₀, fun n hn => ?_⟩
  obtain ⟨e, hlaw, he⟩ := h n hn
  refine ⟨e, hlaw, ?_⟩
  intro a w r T _ μ _ F S H
  have hpow : (w:ℝ)^C ≤ (w:ℝ)^⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast H.positive) (Nat.le_ceil C)
  have ht := he a w r H.addresses H.words H.registers T μ F S H.event_integrable
    H.success_integrable H.updates_integrable H.success
    (H.budget.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)))
  refine ⟨ht, fun ir => ?_⟩
  have hu : 0 ≤ c * (Real.log n / Real.log (Real.log n))^2 := mul_nonneg hc.le (sq_nonneg _)
  have h2 : (c * (Real.log n / Real.log (Real.log n))^2) * ∫ z, slowCorrect e (F z) (S z)
      (c * (Real.log n / Real.log (Real.log n))^2) ∂μ ≤ ∫ z, initialReads e (F z) (S z) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (H.event_integrable.const_mul _) ir fun z => read_charge e (F z) (S z) _
  linarith [mul_le_mul_of_nonneg_left ht.le hu]

/-- Corollary A.2 is not vacuous. -/
theorem bounded_tail_met (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (e : Inputs n) (u : ℝ),
      ∃ (a w r : ℕ) (M : Machine a w r) (R : Last a w r),
        BoundedTail C e u (Measure.dirac ()) (fun _ : Unit => M) (fun _ => R) ∧
        Integrable (fun _ : Unit => initialReads e M R) (Measure.dirac ()) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [assumptions_met C hC, hlog.eventually (eventually_ge_atTop 5)] with n h hl e u
  obtain ⟨a, w, r, M, H⟩ := h e
  have hm : 5*Real.log n ≤ (Real.log n)^2 := by nlinarith
  refine ⟨a, w, r, M, totalLast M, ?_, integrable_const _⟩
  exact {
    positive := H.positive
    addresses := H.addresses.trans hm
    words := H.words.trans hm
    registers := H.registers.trans hm
    event_integrable := integrable_const _
    success_integrable := integrable_const _
    updates_integrable := H.updates_integrable
    success := by
      have hs := H.bounded.success
      simp only [lastAccuracy_total]
      exact hs
    budget := H.budget }

end
end Audit

/-! ## The lemmas of Sections 2, 5 and 6 -/

noncomputable section
namespace RangeParityQuadratic.PaperButterfly
open RangeParity Moment Finset
open scoped Classical
variable {B ℓ t r W : ℕ} {M : Type*} [Fintype M]

/-- Equation (1) of Lemma 2.1 for the butterfly of even depth 2t. The message
`choose x` has at most r W^14 = k bits, and the output is `g`. The absolute
value is inside the average over the table. -/
theorem protocolAbs (hd : 2*t ≤ ℓ) (hW : 4 ≤ W) (heven : Even W) (hB : B = W^8)
    (hM : Fintype.card M ≤ 2^(r*W^14))
    (g : M → Batch ℓ B r → ℝ) (choose : Table (2*t) B → M)
    (Γ : ℝ) (hΓ : 0 ≤ Γ) (hg : ∀ m b, |g m b| ≤ Γ) :
    mean (fun x => |correlation hd (fun b => if disjoint hd b then g (choose x) b else 0) x|) ≤
      Γ * (2^r * (W : ℝ) ^ (-((r : ℝ) * (2*t : ℕ) / 4))) := by
  have hw : 0 < W := by omega
  have hv : W^14 ≠ 0 := by positivity
  rcases hΓ.eq_or_lt with hzero | hpos
  · subst Γ
    have hz (m : M) (b : Batch ℓ B r) : (if disjoint hd b then g m b else 0) = 0 := by
      split
      · exact abs_nonpos_iff.mp (hg m b)
      · rfl
    simp [hz, correlation, mean]
  let φ := fun (m : M) (b : Batch ℓ B r) => if disjoint hd b then g m b / Γ else 0
  let c : ℝ := (W : ℝ) ^ (-((r : ℝ) * (2*t : ℕ) / 4))
  have hc : 0 ≤ c := by positivity
  have h1 (m : M) (b : Batch ℓ B r) : |φ m b| ≤ 1 := by
    dsimp only [φ]
    split
    · rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
      exact hg m b
    · simp
  have h2 (m : M) (b : Batch ℓ B r) (h : φ m b ≠ 0) : disjoint hd b := by
    by_contra hb
    exact h (if_neg hb)
  have hmom (m : M) : mean (fun x => |correlation hd (φ m) x| ^ (W^14)) ≤ c ^ (W^14) := by
    have h := moment hd hW heven hB (φ m) (h1 m) (h2 m)
    have h0 : 0 ≤ mean (fun x => |correlation hd (φ m) x| ^ (W^14)) := by
      unfold mean
      positivity
    have := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) h (W^14)
    rwa [Real.rpow_inv_natCast_pow h0 hv] at this
  have hall : mean (fun x => |correlation hd (φ (choose x)) x|) ≤ 2^r * c := by
    apply le_of_pow_le_pow_left₀ hv (by positivity)
    refine (advice_bound (fun m x => correlation hd (φ m) x) choose hmom).trans ?_
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hM) (by positivity)
  have aux (x : Table (2*t) B) :
      correlation hd (fun b => if disjoint hd b then g (choose x) b else 0) x =
      Γ * correlation hd (φ (choose x)) x := by
    unfold correlation
    rw [← mean_mul]
    congr 1
    funext b
    dsimp only [φ]
    split
    · rw [← mul_assoc, mul_div_cancel₀ _ hpos.ne']
    · simp
  simp_rw [aux, abs_mul, abs_of_pos hpos]
  rw [mean_mul]
  exact mul_le_mul_of_nonneg_left hall hpos.le

/-- The queries N(y) that share a group with y at some even layer. -/
def conflicts (hd : 2*t ≤ ℓ) (y : Query ℓ B) : Finset (Query ℓ B) :=
  univ.filter fun q => ∃ s, group hd s q = group hd s y

/-- Every group at an even layer has at most mB/k queries, where m is the
number of all queries and k = B^(2t). -/
theorem group_card (hd : 2*t ≤ ℓ) (hB : 0 < B) (s : Fin t) (y : Query ℓ B) :
    ((univ.filter fun q => group hd s q = group hd s y).card : ℝ) ≤
      (Fintype.card (Query ℓ B) : ℝ) * B / (B:ℝ)^(2*t) := by
  have ht : 0 < t := s.pos
  let e := Paired.unpack (t := t) B hd
  have he : (univ.filter fun q => group hd s q = group hd s y) =
      (univ.filter fun p => Butterfly.name (Paired.src B hd) s p =
        Butterfly.name (Paired.src B hd) s (e.symm y)).map e.toEmbedding := by
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.coe_toEmbedding, group_eq]
    constructor
    · intro h
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      change group hd s (e (e.symm q)) = group hd s (e (e.symm y))
      rwa [e.apply_symm_apply, e.apply_symm_apply]
    · rintro ⟨p, hp, rfl⟩
      change group hd s (e p) = group hd s (e (e.symm y)) at hp
      rwa [e.apply_symm_apply] at hp
  have hc : B^(2*ℓ-(2*t-1)) * B^(2*t) = Fintype.card (Query ℓ B) * B := by
    rw [← Fintype.card_congr e, ← Paired.card_query B hd, mul_assoc, ← pow_succ]
    congr 2
    omega
  rw [he, card_map, le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((B^(2*ℓ-(2*t-1)) : ℕ) : ℝ) * (B:ℝ)^(2*t) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine Nat.cast_le.mpr (le_trans (card_le_card fun p hp => ?_)
        (Paired.fibers B hd s (e.symm y)))
      simpa only [mem_filter, mem_univ, true_and] using hp
    _ = _ := by exact_mod_cast hc

/-- Lemma 6.1 for the butterfly of depth d = 2t, where k = B^d and m is the
number of queries. The first part says that Δ = (d/2)mB/k bounds the size of
every N(y). -/
theorem signed_batch (hd : 2*t ≤ ℓ) (ht : 0 < t) (hB : 0 < B) (Δ : ℝ)
    (hΔ : Δ = t * ((Fintype.card (Query ℓ B) : ℝ) * B / (B:ℝ)^(2*t))) :
    (∀ y : Query ℓ B, ((conflicts hd y).card : ℝ) ≤ Δ) ∧
    (r * Δ / Fintype.card (Query ℓ B) ≤ 1/4096 →
      ∀ f : Query ℓ B → ℝ, (∀ q, |f q| ≤ 1) → 1/8 ≤ mean f →
        (1/16:ℝ)^r ≤ mean (fun b : Batch ℓ B r =>
          if disjoint hd b then ∏ j, f (b j) else 0)) := by
  constructor
  · intro y
    have he : conflicts hd y =
        univ.biUnion fun s => univ.filter fun q => group hd s q = group hd s y := by
      ext q
      simp [conflicts]
    calc
      ((conflicts hd y).card : ℝ) ≤
          ∑ s : Fin t, ((univ.filter fun q => group hd s q = group hd s y).card : ℝ) := by
        rw [he]
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ _s : Fin t, (Fintype.card (Query ℓ B) : ℝ) * B / (B:ℝ)^(2*t) :=
        sum_le_sum fun s _ => group_card hd hB s y
      _ = Δ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hΔ]
  · intro hs f hf hm
    letI : NeZero B := ⟨hB.ne'⟩
    let e := Paired.unpack (t := t) B hd
    have hc : ((B^(2*ℓ-(2*t-1)) : ℕ) : ℝ) =
        (Fintype.card (Query ℓ B) : ℝ) * B / (B:ℝ)^(2*t) := by
      rw [eq_div_iff (by positivity)]
      have h : B^(2*ℓ-(2*t-1)) * B^(2*t) = Fintype.card (Query ℓ B) * B := by
        rw [← Fintype.card_congr e, ← Paired.card_query B hd, mul_assoc, ← pow_succ]
        congr 2
        omega
      exact_mod_cast h
    have h := SignedBatch.row (r := r) ht (Paired.fibers B hd)
      (by
        rw [hc, Fintype.card_congr e]
        refine le_of_eq_of_le ?_ hs
        rw [hΔ]
        ring)
      (f ∘ e) (fun q => hf _) (by
        change 1/8 ≤ mean (fun x => f (e x))
        rwa [mean_equiv e f])
    rw [← mean_equiv (unpack B r hd)]
    refine h.trans_eq (congrArg mean ?_)
    funext b
    exact if_congr (regular_iff hd b) rfl rfl

end RangeParityQuadratic.PaperButterfly

namespace RangeParityQuadratic.Frame
open RangeParity.Moment Bridge Good
open scoped Classical
variable {α J X B : Type} [Fintype α] [Fintype J] [Fintype X] {W : ℝ} {n r h T : ℕ}
variable (F : Frame α J X B W n (r*T)) (qs : J → B → Fin r → Query α n T)

/-! Here `x` is the hidden table at a fixed exterior, `F.part x` the initial
public record, `(F.law (F.part x)).H x` the history, and `b` the batch. The
sampling probability is p = W^(-24), and `Cancel.avg` averages over the public
sample. The joint budget is A = r*h. -/

/-- Lemma 5.1 with the individual test. For every fixed history and batch,
the estimator before truncation and the overflow test has expectation
F(H, q), the product of the individually capped answers. -/
theorem signed_cancellation (hW : 0 < W) (x : X) (b : B) :
    Cancel.avg (1/W^24)
      (Cancel.estimate (1/W^24) (F.signedTree qs h (F.part x) x b) (r*h) []) =
    ∏ j, if (paid ((F.law (F.part x)).H x) (qs (F.part x) b j)).card ≤ h
      then answer ((F.law (F.part x)).H x) (qs (F.part x) b j) else 0 := by
  rw [Cancel.cancellation (by positivity)]
  exact SignedCaps.target_eq _ _ _ _ _

/-- Lemma 5.2 for the program with the individual test. The test changes
only the values at the leaves, so branches are counted before it. -/
theorem signed_weight (hW : 1 ≤ W) (b : B) :
    mean (fun x => Cancel.avg (1/W^24)
      (Cancel.weight (1/W^24) W (F.signedTree qs h (F.part x) x b) (r*h) [])) ≤
      Real.exp (2 * ((r*T : ℕ) : ℝ) / W) := by
  have hp : 0 < 1 / W^24 := by positivity
  let f := fun j x => Cancel.avg (1/W^24)
    (Cancel.weight (1/W^24) W (F.signedTree qs h j x b) (r*h) [])
  change mean (fun x => f (F.part x) x) ≤ _
  rw [F.fibers f]
  calc
    _ ≤ ∑ j, F.prior j * Real.exp (2 * ((r*T : ℕ) : ℝ) / W) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (F.nonneg j)
      refine le_trans (le_of_eq ?_) ((F.law j).weight hW (Good.batch (qs j b)) (r*h))
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [f]
      congr 2
      funext s
      exact SignedCaps.weight_eq _ _ _ _ _ _ _ _ _ _
    _ = _ := by rw [← Finset.sum_mul, F.total, one_mul]

/-- Corollary 5.3 with the individual test. The last bound is W^(-A/2),
written with a square root. The hypothesis `ho` is the overflow bound
W^(-76A) of Lemma 4.1 for every public record. The proof of the main theorem
establishes `ho` and `ht` for its parameters, where W is at least 2^16. -/
theorem signed_corollary (hqs : ∀ j b, (Good.batch (qs j b)).safe)
    (hW : 16 ≤ W) (hr : 1 ≤ r) (hh : 1 ≤ h)
    (ht : Real.exp (2 * (T : ℝ) / W) ≤ 2) (ho : F.rare (r*h)) (b : B) :
    (∀ x s, |F.signedRaw qs h x b s| ≤ W^(75*(r*h))) ∧
    mean (fun x => |F.signedValue qs h x b - F.signedTruth qs h x b|) ≤
      1 / Real.sqrt (W^(r*h)) := by
  have hw : (2:ℝ) ≤ W := by linarith
  refine ⟨fun x s => Simulation.output_bound hw _ (SignedCaps.bounded _ _ _ _ _ (hqs _ _)) _ _ _, ?_⟩
  let f := fun j x => |Cancel.avg (1/W^24)
    (Simulation.output W (F.signedTree qs h j x b) (r*h) (F.over j x)) -
    Cancel.target (F.signedTree qs h j x b) (r*h)|
  change mean (fun x => f (F.part x) x) ≤ _
  rw [F.fibers f]
  calc
    _ ≤ ∑ j, F.prior j * (1 / Real.sqrt (W^(r*h))) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (F.nonneg j)
      have hz := (F.law j).weight (show 1 ≤ W by linarith) (Good.batch (qs j b)) (r*h)
      have heq (x : X) : Cancel.weight (1/W^24) W (F.signedTree qs h j x b) (r*h) [] =
          Cancel.weight (1/W^24) W (program (F.law j).kernel W (Good.batch (qs j b))
            ((F.law j).H x)) (r*h) [] :=
        funext fun _ => SignedCaps.weight_eq _ _ _ _ _ _ _ _ _ _
      simp_rw [← heq] at hz
      exact (Simulation.simulation hw _
        (fun x => SignedCaps.bounded _ _ _ ((F.law j).H x) h (hqs j b)) (r*h) _ (F.over j)
        (F.law j).m (F.law j).hm _ hz (ho j)).trans
        (ManuscriptChecks.error_sqrt hW hr hh ht)
    _ = _ := by rw [← Finset.sum_mul, F.total, one_mul]

end RangeParityQuadratic.Frame
end

#print axioms ButterflyLB.average_success
#print axioms ButterflyLB.path_bounded_error_tight
#print axioms ButterflyLB.path_third_tail_real
#print axioms ButterflyLB.bounded_tail_met
#print axioms Audit.flat_bounded_error_real
#print axioms Audit.bounded_met
#print axioms Audit.flat_third_tail_real
#print axioms Audit.bounded_tail_met
#print axioms RangeParityQuadratic.PaperButterfly.protocolAbs
#print axioms RangeParityQuadratic.PaperButterfly.signed_batch
#print axioms RangeParityQuadratic.Frame.signed_cancellation
#print axioms RangeParityQuadratic.Frame.signed_weight
#print axioms RangeParityQuadratic.Frame.signed_corollary
