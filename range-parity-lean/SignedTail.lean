import SignedCompare

/-!
# A tail lower bound for abortable final queries at error 1/3

The query returns an optional bit. We charge the number of distinct initial
words it reads, using the read/write semantics of `Audit.finish`. Aborts
contribute zero to the signed score. A returned wrong bit contributes minus
one inside the cutoff. No correctness event is used for conditioning.
-/

noncomputable section
namespace RangeParity.Online.Params
open Finset Geometry Moment RangeParityQuadratic MeasureTheory
open RangeParityQuadratic.Adaptive RangeParityQuadratic.Frequency
open scoped Classical
set_option maxHeartbeats 2000000

variable (p : Params) {A : ℕ} [NeZero A]
section
variable {σ : Type} (M : σ → p.Algorithm A A) (past : σ → ℕ → Option Point)
  (R : σ → p.FinalQuery A) (K : ℕ)

/-- The actual signed score with the first-read cutoff. -/
def tailScore (x : p.Hist σ) (q : p.Ask) : ℝ :=
  sign (p.truth x.1.2 x.2 q) *
    Adaptive.score (p.cutoffQ K) (p.askTree M past R x q) (p.state M past x).mem

/-- The signed score of the simulated query after the local paid cap. -/
def tailLeaf (i : p.Ix) (x : p.Hist σ) (q : p.Ask) : ℝ :=
  let H := p.tail_truthHist M past R K i x
  let Q := p.tail_resultQ M past R K i x q
  p.hiddenSign i x q * (if (Good.paid H Q).card ≤ p.allowance then Good.answer H Q else 0)

omit [NeZero A] in
theorem tailScore_le (x : p.Hist σ) (q : p.Ask) : p.tailScore M past R K x q ≤ 1 := by
  unfold tailScore Adaptive.score
  split
  · cases response (p.askTree M past R x q) (p.state M past x).mem with
    | none => norm_num
    | some y => cases y <;> cases p.truth x.1.2 x.2 q <;> norm_num [sign]
  · norm_num

/-- The two discarded events cost at most one apiece, even on erroneous runs. -/
theorem tailScore_charge (i : p.Ix) (x : p.Hist σ) (q : p.Ask) :
    p.tailScore M past R K x q ≤ p.tailLeaf M past R K i x q +
      (if p.validQ M past i x then 0 else 1) +
      (p.tail_payQ M past R K i x q : ℝ) * (1 / p.allowance) := by
  have hp : 0 < (p.allowance:ℝ) := by exact_mod_cast p.allowance_pos
  have hn : 0 ≤ (p.tail_payQ M past R K i x q : ℝ) * (1 / p.allowance) := by positivity
  have h1 := p.tailScore_le M past R K x q
  dsimp only [tailLeaf]
  cases hv : p.validQ M past i x with
  | false =>
    simp only [p.tail_result_abort M past R K i x q hv, ite_self, mul_zero,
      Bool.false_eq_true, if_false, zero_add]
    exact le_add_of_le_of_nonneg h1 hn
  | true =>
    rw [if_pos rfl, add_zero]
    split
    · rw [p.tail_result_real M past R K i x q hv, partial_eval _ _ _ _ _ (p.cutoff_le K)]
      apply le_add_of_le_of_nonneg _ hn
      unfold tailScore
      rw [p.truthQ i x q, ← mul_assoc]
      unfold hiddenSign edgeCode
      generalize ExposureDigits.hidden _ _ _ _ = b
      generalize p.outsideBit i _ _ = a
      cases b <;> cases a <;> simp [sign]
    · rename_i over
      have h2 := (le_of_not_ge over).trans (p.tail_result_paid M past R K i x q hv)
      rw [mul_zero, zero_add, ← mul_div_assoc, mul_one]
      exact h1.trans ((le_div_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast h2))

variable [Fintype σ] [Nonempty σ]

/-- Apply signed batching on the restored exterior without selecting a set
of inputs where the algorithm is correct. -/
theorem tailLeaf_lt (i : p.Ix) (pair : A*A+1 ≤ 2^p.W) :
    mean (fun x => mean (p.tailLeaf M past R K i x)) < 1/4 := by
  by_contra! hi
  rw [← eqv (p.cutQ (σ := σ) i).symm, Batching.joint_mean] at hi
  obtain ⟨z,hz⟩ := Frequency.select hi
  have hrow : (1/4:ℝ) ≤ mean fun x =>
      mean (p.tailLeaf M past R K i (p.restore i z x)) := by
    exact (Paired.mean_project (p.edgeCode i)
      (fun y => mean (p.tailLeaf M past R K i ((p.cutQ i).symm (z,y))))).symm ▸ hz
  refine p.signedCompareQ i pair (p.tail_partitionQ M past R K p.capQ i z)
    (p.tail_replies M past R K p.capQ i z)
    (fun j y => p.tail_programQ M past R K i z j (p.queriesQ i y))
    (fun j y => p.tail_program_safe M past R K i z j _)
    (fun x => p.tail_pos_size M past R K p.capQ i _ p.cap_le)
    (hrow.trans (mean_mono ?_))
  intro x
  rw [← eqv (p.queriesQ i)]
  refine mean_mono fun y => ?_
  rw [tailLeaf, p.tail_hist_restore, p.tail_result_restore, p.hidden_restore]
  exact le_rfl

/-- The paid and invalid-history losses are each at most 1/(8K). -/
theorem deterministic_signed_tail (hK : 2 ≤ K) (hK' : K ≤ p.W)
    (pair : A*A+1 ≤ 2^p.W)
    (hu : p.totalCost M past ≤ 4 * (p.N:ℝ) * p.W^3) :
    mean (fun x => mean (p.tailScore M past R K x)) < 1/4 + 2 * ((1/(K:ℝ))/8) := by
  let cost := fun i x => mean (fun q => (p.tail_payQ M past R K i x q : ℝ))
  have h (x : p.Hist σ) : (∑ i, cost i x) ≤
      (univ : Finset p.Ix).card * ((1/(K:ℝ))/8 * p.allowance) := by
    simpa only [cost, mean_eq] using p.tail_chargeQ M past R K hK hK' x
  have hb : (∑ i, mean (cost i)) ≤ ∑ _i : p.Ix, (1/(K:ℝ))/8 * p.allowance := by
    rw [sum_const, nsmul_eq_mul]
    have hs := (mean_mono h).trans (Frame.mean_const _).le
    simp only [mean, ← Finset.mul_sum] at hs ⊢
    rw [Finset.sum_comm]
    exact hs
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hb
  have hrow (x : p.Hist σ) := mean_mono (p.tailScore_charge M past R K i x)
  simp only [Frame.mean_add, avg_right, Frame.mean_const] at hrow
  have hm := mean_mono hrow
  simp only [Frame.mean_add, avg_right] at hm
  have hinv := p.invalid_tail M past i K hK hK' hu
  have hp : 0 < (p.allowance:ℝ) := by exact_mod_cast p.allowance_pos
  have hh := mul_le_mul_of_nonneg_right hi (show 0 ≤ 1/(p.allowance:ℝ) by positivity)
  rw [mul_assoc, mul_one_div (p.allowance:ℝ), div_self hp.ne', mul_one] at hh
  unfold cost at hh
  linarith only [hh, hinv, hm, p.tailLeaf_lt M past R K i pair]

end

/-- The average truncated signed correlation of one fixed tape. -/
def signedQuick (M : p.Algorithm A A) (R : p.FinalQuery A) (K : ℕ) : ℝ :=
  mean fun x : p.Hist Unit =>
    mean (p.tailScore (fun _ => M) (fun _ _ => none) (fun _ => R) K x)

omit [NeZero A] in
theorem signedQuick_le (M : p.Algorithm A A) (R : p.FinalQuery A) (K : ℕ) :
    p.signedQuick M R K ≤ 1 := by
  refine (mean_mono (g := fun _ => (1:ℝ)) ?_).trans (Frame.mean_const _).le
  intro x
  exact (mean_mono (p.tailScore_le _ _ _ _ x)).trans (Frame.mean_const _).le

end RangeParity.Online.Params
end

noncomputable section
namespace Audit
open RangeParity RangeParity.Online RangeParity.Online.Params MeasureTheory
open RangeParityQuadratic Moment _root_.Filter
set_option maxHeartbeats 2000000

variable {a w r b n : ℕ}

/-- Unconditional chance of returning the correct bit. An abort is a failure. -/
def lastAccuracy (e : Inputs n) (M : Machine a w r) (R : Last a w r) : ℝ :=
  uniform fun z : e.X × e.S => uniform fun j : e.J =>
    let l := stopped e z.1 z.2
    let q := e.query j
    if (finish M R l q).1 = some (parity l q) then (1:ℝ) else 0

/-- Unconditional chance of returning the correct bit while reading more
than `u` distinct initial words. -/
def slowCorrect (e : Inputs n) (M : Machine a w r) (R : Last a w r) (u : ℝ) : ℝ :=
  uniform fun z : e.X × e.S => uniform fun j : e.J =>
    let l := stopped e z.1 z.2
    let q := e.query j
    let y := finish M R l q
    if y.1 = some (parity l q) ∧ u < (y.2:ℝ) then (1:ℝ) else 0

private theorem score_trade (b : Bool) (v : Option Bool) (d s : ℕ) (u : ℝ)
    (hs : (d:ℝ) ≤ u → d ≤ s) :
    2 * (if v = some b then (1:ℝ) else 0) ≤
      sign b * (if d ≤ s then (v.map sign).getD (0:ℝ) else 0) + 1 +
      (if v = some b ∧ u < (d:ℝ) then (1:ℝ) else 0) := by
  by_cases h : d ≤ s
  · cases b <;> rcases v with _|(_|_) <;> simp [h, sign] <;> split <;> norm_num
  · have hl := lt_of_not_ge (mt hs h)
    simp only [h, if_false, mul_zero, zero_add, hl, and_true]
    split <;> norm_num

/-- Transfer the signed bound to the flat semantics, with no monotonicity
assumption on the truncated signed score as the cutoff changes. -/
theorem signed_tail_transfer (p : Params) (fit : 32*(p.L+1)*p.N+1 ≤ n)
    (ha : a ≤ b) (hw : w ≤ b) (hr : r ≤ p.W) (M : Machine a w r) (R : Last a w r)
    {K : ℕ} {u : ℝ} (hs : ∀ d : ℕ, (d:ℝ) ≤ u → d ≤ p.cutoffQ K) :
    2 * lastAccuracy (flatLaw p fit) M R ≤
      p.signedQuick (compile p ha hw hr M) (finalTree p ha hw hr R) K + 1 +
        slowCorrect (flatLaw p fit) M R u := by
  let F := compile p ha hw hr M
  let S := finalTree p ha hw hr R
  let out := fun (x : p.Hist Unit) (q : p.Ask) =>
    finish M R (stopped (flatLaw p fit) x.1 x.2) (p.ask q)
  let right := fun (x : p.Hist Unit) (q : p.Ask) =>
    (out x q).1 = some (parity (stopped (flatLaw p fit) x.1 x.2) (p.ask q))
  have h (x : p.Hist Unit) (q : p.Ask) :
      2 * (if right x q then (1:ℝ) else 0) ≤
      p.tailScore (fun _ => F) (fun _ _ => none) (fun _ => S) K x q + 1 +
        (if right x q ∧ u < ((out x q).2:ℝ) then (1:ℝ) else 0) := by
    rcases x with ⟨⟨⟨⟩,X⟩,t⟩
    change _ ≤ sign (p.truth X t q) *
      (if p.distinctReads F S X t q ≤ p.cutoffQ K
       then ((p.reply F S X t q).map sign).getD (0:ℝ) else 0) + 1 + _
    have he : (p.reply F S X t q, p.distinctReads F S X t q) = out (((),X),t) q := by
      unfold out
      rw [stopped_eq]
      exact finish_eq p ha hw hr M R X t q
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    dsimp only at h1 h2
    have ht : p.truth X t q = parity (stopped (flatLaw p fit) ((),X) t) (p.ask q) := by
      rw [stopped_eq, (p.legalStream fit X q).2.2.2.2 t, parity_eq]
    rw [h1,h2,ht]
    exact score_trade _ _ _ _ _ (hs _)
  have hrow (x : p.Hist Unit) := mean_mono (h x)
  simp only [Frame.mean_add, mean_mul, Frame.mean_const] at hrow
  have hm := mean_mono hrow
  simp only [Frame.mean_add, mean_mul, Frame.mean_const] at hm
  exact hm


/-- On a machine-independent law of flat insertions, every algorithm of
average accuracy at least 2/3 and expected amortized update cost at most
`w^C` returns the correct bit after more than a quadratic threshold of
distinct initial reads with unconditional probability greater than 5/96. -/
theorem flat_third_tail (C : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Inputs n,
      (∃ p : Params, Recipe C n p ∧ ∃ fit : 32*(p.L+1)*p.N+1 ≤ n, e = flatLaw p fit) ∧
      let u := c * (Real.log n / Real.log (Real.log n))^2
      ∀ a w r : ℕ, (a:ℝ) ≤ (Real.log n)^2 → (w:ℝ) ≤ (Real.log n)^2 →
        (r:ℝ) ≤ (Real.log n)^2 →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine a w r) (S : T → Last a w r),
        Integrable (fun t => slowCorrect e (F t) (S t) u) μ →
        Integrable (fun t => lastAccuracy e (F t) (S t)) μ →
        Integrable (fun t => updates e (F t)) μ →
        (2:ℝ)/3 ≤ (∫ z, lastAccuracy e (F z) (S z) ∂μ) →
        (∫ z, updates e (F z) ∂μ) ≤ e.m * (w:ℝ)^C →
        (5:ℝ)/96 < (∫ z, slowCorrect e (F z) (S z) u ∂μ) := by
  have hk := quadraticConstant_pos (2*C+2)
  refine ⟨1/(quadraticConstant (2*C+2) * 60000 * 16), by positivity, ?_⟩
  obtain ⟨law,h⟩ := choose_recipe C
  apply eventually_atTop.mp
  filter_upwards [h] with n hn
  let p := law n
  obtain ⟨hg,_,hd,hbits⟩ := hn.2
  refine ⟨flatLaw p hg,⟨p,hn.1,hg,rfl⟩,?_⟩
  intro u a w r haz hwz hrz T m μ hμ F S iq ia iu he hu
  let b := max a (max w r)
  have ha : a ≤ b := le_max_left _ _
  have hw : w ≤ b := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr : r ≤ b := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb : (b:ℝ) ≤ (Real.log n)^2 := by
    unfold b
    rw [Nat.cast_max,Nat.cast_max]
    exact max_le haz (max_le hwz hrz)
  obtain ⟨pair,ht⟩ := hbits b (2^b) hb le_rfl
  have hb' : b ≤ p.W := by
    by_contra! hsmall
    have hh : 2^p.W < 2^b := Nat.pow_lt_pow_right (by decide) hsmall
    have hmul := Nat.le_mul_of_pos_right (2^b) (show 0 < 2^b by positivity)
    exact hh.not_ge ((hmul.trans (Nat.le_succ _)).trans pair)
  have hreg := hr.trans hb'
  let G := fun t => compile p ha hw hreg (F t)
  have eqU : (fun t => p.U (G t)) = (fun t => updates (flatLaw p hg) (F t)) :=
    funext (fun _ => updateMean p hg ha hw hreg _)
  let R := fun t => finalTree p ha hw hreg (S t)
  have ht' : 8 * (w:ℝ)^C ≤ p.W :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hw) _) (by norm_num)).trans ht
  have hue : (∫ z, p.U (G z) ∂μ) ≤ 2 * (p.N:ℝ) * 4 * p.L * (w:ℝ)^C := by
    rw [eqU]
    apply hu.trans_eq
    change ((2*p.N*(4*p.L):ℕ):ℝ) * _ = _
    push_cast
    ring

  have hue' : (∫ z, p.U (G z) ∂μ) ≤ (p.N:ℝ)*p.W^2 := by
    refine hue.trans ?_
    have hlw : (p.L:ℝ) ≤ p.W := by exact_mod_cast p.fits
    calc
      _ = (p.N:ℝ)*((p.L:ℝ)*(8*(w:ℝ)^C)) := by ring
      _ ≤ (p.N:ℝ) * ((p.L:ℝ) * p.W) := by gcongr
      _ ≤ (p.N:ℝ) * ((p.W:ℝ) * p.W) := by gcongr
      _ = _ := by rw [sq]
  let v := fun z => 2 * lastAccuracy (flatLaw p hg) (F z) (S z) -
    slowCorrect (flatLaw p hg) (F z) (S z) u - 5/4
  have hv (z : T) : v z ≤ p.signedQuick (G z) (R z) 16 - 1/4 := by
    have hcut : ∀ d : ℕ, (d:ℝ) ≤ u → d ≤ p.cutoffQ 16 := by
      simpa only [Nat.cast_ofNat] using p.cutoff_lower hk hd (K := 16) (by decide)
    have ht := signed_tail_transfer p hg ha hw hreg (F z) (S z) hcut
    unfold v G R
    linarith only [ht]
  have hW : 64 ≤ p.W := (by decide : 64 ≤ 8192).trans p.zlb
  have hh : (∫ z, v z ∂μ) < 2/(64:ℝ) := by
    have hv' : Integrable v μ := ((ia.const_mul 2).sub iq).sub (integrable_const _)
    have h := p.random_tail μ v (fun z => p.U (G z)) 64 (by decide) hW hv'
      (by rw [eqU]; exact iu) (fun z => (p.costs_nonneg (G z)).2)
      (fun z => by linarith only [hv z, p.signedQuick_le (G z) (R z) 16]) hue' (by
        apply Filter.Eventually.of_forall
        intro z hz
        have hdet : p.signedQuick (G z) (R z) 16 < 1/4 + 2 * ((1/(16:ℝ))/8) := by
          simpa only [Nat.cast_ofNat] using
            p.deterministic_signed_tail (fun _ : Unit => G z) (fun _ _ => none)
              (fun _ => R z) 16 (by decide) ((by decide : 16 ≤ 64).trans hW) pair hz
        norm_num only [Nat.cast_ofNat]
        linarith only [hv z, hdet])
    simpa only [Nat.cast_ofNat] using h
  unfold v at hh
  rw [integral_sub ((ia.const_mul 2).sub' iq) (integrable_const _),
    integral_sub (ia.const_mul 2) iq, integral_const_mul, integral_const,
    measureReal_univ_eq_one, one_smul] at hh
  linarith only [hh, he]

end Audit
end

#print axioms Audit.flat_third_tail
