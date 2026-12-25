import SignedCompare

/-!
# A distributional bounded-error lower bound for dynamic dominance parity

The input law, costs, and flat evaluator are those of RangeParityV6. The
final theorem assumes a single lower bound on average accuracy over both
the input law and the machine's independent random seed. At accuracy 2/3
we recover the quadratic exponent without any amplification.
-/

noncomputable section
namespace RangeParity.Online.Params
open Finset Geometry Moment RangeParityQuadratic MeasureTheory
open RangeParityQuadratic.Frequency
open scoped Classical
set_option maxHeartbeats 2000000

private theorem reply_unit {α : Type} {n t : ℕ} (H : Bridge.History α)
    (q : Bridge.Query α n t) (hs : q.safe) : |Good.answer H q| ≤ 1 := by
  induction q with
  | leaf _ => exact hs
  | skip _ ih => exact ih hs
  | @ask j _ old fresh iho ihf =>
    obtain ⟨ho,hf⟩ := hs
    cases he : H.word j with
    | none => simpa only [Good.answer, he] using iho ho
    | some v => simpa only [Good.answer, he] using ihf v (hf v)

variable (p : Params) {A : ℕ} [NeZero A]
section
variable {σ : Type} (M : σ → p.Algorithm A A) (past : σ → ℕ → Option Point)

/-- Signed correlation contribution after the *individual* paid cap. -/
def signedLeaf (i : p.Ix) (x : p.Hist σ) (q : p.Ask) : ℝ :=
  p.hiddenSign i x q *
    (if (Good.paid (p.truthHist M past i x) (p.resultQ M past i x q)).card ≤ p.allowance
    then Good.answer (p.truthHist M past i x) (p.resultQ M past i x q) else 0)

theorem signedLeaf_lower (i : p.Ix) (x : p.Hist σ) (q : p.Ask) :
    -1 ≤ p.signedLeaf M past i x q := by
  have h : |p.hiddenSign i x q| = 1 := by
    unfold hiddenSign sign
    split <;> norm_num
  apply (abs_le.mp _).1
  unfold signedLeaf
  rw [abs_mul, h, one_mul]
  split
  · exact reply_unit _ _ (p.program_safe M past i _ _ q)
  · norm_num

/-- An erroneous answer can lose at most two units. Successful queries
outside the good set have nonnegative contribution, even when slow. -/
theorem signedLeaf_charge (i : p.Ix) (x : p.Hist σ) (q : p.Ask) :
    (if p.goodQ M past i x q then (1:ℝ) else 0) +
      2 * (if p.success M past x q then (1:ℝ) else 0) ≤
    p.signedLeaf M past i x q + 2 := by
  by_cases hc : p.success M past x q = true
  · rw [if_pos hc]
    have ok : p.answer M past x q = p.truth x.1.2 x.2 q := of_decide_eq_true hc
    unfold signedLeaf
    by_cases hg : p.goodQ M past i x q
    · obtain ⟨he,hcost⟩ := p.answer_goodQ M past i x q ok hg
      rw [if_pos hg, if_pos hcost, he]
      norm_num
    · rw [if_neg hg]
      split
      · rcases p.answerQ M past i x q ok with he|he
        · rw [he, mul_zero]
          norm_num
        · rw [he]
          norm_num
      · norm_num
  · rw [if_neg hc]
    have hl := p.signedLeaf_lower M past i x q
    split <;> linarith only [hl]

variable [Fintype σ] [Nonempty σ]

/-- Select an exterior by averaging the signed score itself. Reindexing
the remaining input and query identifies the comparison experiment. -/
theorem signedMean_lt (i : p.Ix) (pair : A*A+1 ≤ 2^p.W) :
    mean (fun x => mean (p.signedLeaf M past i x)) < 1/4 := by
  by_contra! hi
  rw [← eqv (p.cutQ (σ := σ) i).symm, Batching.joint_mean] at hi
  obtain ⟨z,hz⟩ := Frequency.select hi
  have hrow : (1/4:ℝ) ≤ mean fun x =>
      mean (p.signedLeaf M past i (p.restore i z x)) := by
    exact (Paired.mean_project (p.edgeCode i)
      (fun y => mean (p.signedLeaf M past i ((p.cutQ i).symm (z,y))))).symm ▸ hz
  refine p.signedCompareQ i pair (p.partitionQ M past p.capQ i z) (p.replies M past p.capQ i z)
    (fun j y => p.programQ M past i z j (p.queriesQ i y))
    (fun j y => p.program_safe M past i z j _) (fun x => p.pos_size M past p.capQ i _ p.cap_le)
    (hrow.trans (mean_mono ?_))
  intro x
  rw [← eqv (p.queriesQ i)]
  refine mean_mono fun y => ?_
  rw [signedLeaf, p.hist_restore, p.result_restore, p.hidden_restore]
  exact le_rfl

/-- Each epoch has an unconditional density bound, including the timeouts. -/
theorem signedMass_upper (i : p.Ix) (pair : A*A+1 ≤ 2^p.W) :
    mean (p.massQ M past i) + 2 * p.accuracy M past ≤ 1/4 + 2 := by
  have hrow (x : p.Hist σ) := mean_mono (p.signedLeaf_charge M past i x)
  simp only [Frame.mean_add, mean_mul, Frame.mean_const] at hrow
  have hm := mean_mono hrow
  simp only [Frame.mean_add, mean_mul, Frame.mean_const] at hm
  unfold massQ
  have hacc : p.accuracy M past = _ := Batching.joint_mean _
  rw [hacc]
  exact hm.trans (add_le_add_right (p.signedMean_lt M past i pair).le 2)

/-- On some epoch the expected paid count is at most 1/16 of the allowance. -/
theorem signedPay :
    ∃ i : p.Ix, mean (fun x => mean (fun q => (p.payQ M past i x q : ℝ))) ≤
        (1/16:ℝ) * p.allowance := by
  let cost := fun i x => mean (fun q => (p.payQ M past i x q : ℝ))
  have h (x : p.Hist σ) : (∑ i, cost i x) ≤
      (univ : Finset p.Ix).card * ((1/16:ℝ) * p.allowance) := by
    simpa only [cost, mean_eq, show (1/2:ℝ)/8 = 1/16 by norm_num] using p.chargeQ M past x
  have hb : (∑ i, mean (cost i)) ≤ ∑ _i : p.Ix, (1/16:ℝ) * p.allowance := by
    rw [sum_const, nsmul_eq_mul]
    have hs := (mean_mono h).trans (Frame.mean_const _).le
    simp only [mean, ← Finset.mul_sum] at hs ⊢
    rw [Finset.sum_comm]
    exact hs
  obtain ⟨i,_,hi⟩ := exists_le_of_sum_le univ_nonempty hb
  exact ⟨i, hi⟩

omit [Fintype σ] [Nonempty σ] in
private theorem density_charge (i : p.Ix) (x : p.Hist σ) (q : p.Ask) :
    (1:ℝ) ≤ (if p.goodQ M past i x q then (1:ℝ) else 0) +
      (if p.validQ M past i x then 0 else 1) +
      (p.payQ M past i x q:ℝ) * (1 / p.allowance) +
      (p.cost M past x q:ℝ) * (1 / ((p.capQ:ℝ)+1)) := by
  have hp : 0 < (p.allowance:ℝ) := by exact_mod_cast p.allowance_pos
  have hc : 0 < (p.capQ:ℝ)+1 := by positivity
  have h1 : 0 ≤ (p.payQ M past i x q:ℝ) * (1 / p.allowance) := by positivity
  have h2 : 0 ≤ (p.cost M past x q:ℝ) * (1 / ((p.capQ:ℝ)+1)) := by positivity
  have hg : (0:ℝ) ≤ (if p.goodQ M past i x q then (1:ℝ) else 0) := by split <;> norm_num
  by_cases hv : p.validQ M past i x = true
  · rw [if_pos hv]
    by_cases hs : p.cost M past x q ≤ p.capQ
    · by_cases h : p.payQ M past i x q ≤ p.allowance
      · rw [if_pos (show p.goodQ M past i x q from ⟨hs,hv,h⟩)]
        linarith
      · have h3 : 1 ≤ (p.payQ M past i x q:ℝ) * (1 / p.allowance) := by
          rw [← mul_div_assoc, mul_one, le_div_iff₀ hp, one_mul]
          exact_mod_cast (le_of_not_ge h)
        linarith
    · have h3 : 1 ≤ (p.cost M past x q:ℝ) * (1 / ((p.capQ:ℝ)+1)) := by
        rw [← mul_div_assoc, mul_one, le_div_iff₀ hc, one_mul]
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hs)
      linarith
  · rw [if_neg hv]
    linarith

/-- Paid probes cost 1/16 in expectation on the selected epoch. Invalid
histories cost at most 1/256. The remaining loss is the timeout rate. -/
theorem signedAdvantage_of_work (pair : A*A+1 ≤ 2^p.W)
    (hu : p.totalCost M past ≤ 4 * (p.N:ℝ) * p.W^3) :
    2 * p.accuracy M past ≤ (337/256:ℝ) +
      p.queryCost M past * (1 / ((p.capQ:ℝ)+1)) := by
  obtain ⟨i,hi⟩ := p.signedPay M past
  have hrow (x : p.Hist σ) := mean_mono (p.density_charge M past i x)
  simp only [Frame.mean_add, avg_right, Frame.mean_const] at hrow
  have hm := mean_mono hrow
  simp only [Frame.mean_add, avg_right, Frame.mean_const] at hm
  have hupp := p.signedMass_upper M past i pair
  have hinv := p.invalid_tail M past i 32 (by decide)
    ((show 32 ≤ 8192 by decide).trans p.zlb) hu
  have hp : 0 < (p.allowance:ℝ) := by exact_mod_cast p.allowance_pos
  have hh := mul_le_mul_of_nonneg_right hi (show 0 ≤ 1/(p.allowance:ℝ) by positivity)
  have hc : (p.allowance:ℝ) * (1 / p.allowance) = 1 := by rw [mul_one_div, div_self hp.ne']
  rw [mul_assoc, hc, mul_one] at hh
  unfold massQ at hupp
  rw [queryCost, Batching.joint_mean]
  norm_num only [Nat.cast_ofNat] at hinv
  linarith only [hh, hinv, hm, hupp]

end

/-- A linear trade-off for every random seed, including expensive update runs. -/
theorem signedAdvantage (M : p.Algorithm A A) (pair : A*A+1 ≤ 2^p.W) :
    2 * p.hit M ≤ 337/256 + p.Q M * (1 / ((p.capQ:ℝ)+1)) +
      p.U M * (1 / (4 * (p.N:ℝ) * p.W^3)) := by
  have hn := p.npos
  have hw : 0 < p.W := by have := p.zlb; omega
  obtain ⟨hq,hu⟩ := p.costs_nonneg M
  rcases le_total (p.U M) (4 * (p.N:ℝ) * p.W^3) with h | h
  · exact le_add_of_le_of_nonneg
      (p.signedAdvantage_of_work (fun _ : Unit => M) (fun _ _ => none) pair h) (by positivity)
  · have hb : 1 ≤ p.U M * (1 / (4 * (p.N:ℝ) * p.W^3)) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), one_mul]
      exact h
    linarith only [hb, p.hit_le M, show 0 ≤ p.Q M * (1 / ((p.capQ:ℝ)+1)) by positivity]

/-- Integrate the linear trade-off. At accuracy 2/3 the leftover fraction
of the query cap is at least 1/128, even after charging all update work. -/
theorem random_bounded_error {T : Type} [MeasurableSpace T] (μ : Measure T)
    [IsProbabilityMeasure μ] (F : T → p.Algorithm A A) (pair : A*A+1 ≤ 2^p.W)
    {tu : ℝ} (ht : 8*tu ≤ p.W)
    (iq : Integrable (fun t => p.Q (F t)) μ)
    (iu : Integrable (fun t => p.U (F t)) μ)
    (ia : Integrable (fun t => p.hit (F t)) μ)
    (ha : (2:ℝ)/3 ≤ ∫ t, p.hit (F t) ∂μ)
    (hu : (∫ t, p.U (F t) ∂μ) ≤ 2 * (p.N:ℝ) * 4 * p.L * tu) :
    (p.levels:ℝ)^2 ≤ 3840000 * (∫ t, p.Q (F t) ∂μ) := by
  let a : ℝ := 1 / ((p.capQ:ℝ)+1)
  let b : ℝ := 1 / (4 * (p.N:ℝ) * p.W^3)
  have hN := p.npos
  have hW : (64:ℝ) ≤ p.W := by exact_mod_cast ((show 64 ≤ 8192 by decide).trans p.zlb)
  have hw : (0:ℝ) < p.W := by linarith
  have hi : (∫ t, 2*p.hit (F t) ∂μ) ≤ ∫ t, 337/256+p.Q (F t)*a+p.U (F t)*b ∂μ :=
    integral_mono (ia.const_mul 2)
      (((integrable_const _).add'' (iq.mul_const a)).add'' (iu.mul_const b))
      (fun t => p.signedAdvantage (F t) pair)
  rw [integral_const_mul, integral_add ((integrable_const _).add'' (iq.mul_const a)) (iu.mul_const b),
    integral_add (integrable_const _) (iq.mul_const a), integral_mul_const, integral_mul_const,
    integral_const, measureReal_univ_eq_one, one_smul] at hi
  have hl : (p.L:ℝ) ≤ p.W := Nat.cast_le.mpr p.fits
  have hu' : (∫ t, p.U (F t) ∂μ) ≤ (p.N:ℝ)*p.W^2 := by
    refine hu.trans ?_
    calc
      _ = (p.N : ℝ) * p.L * (8*tu) := by ring
      _ ≤ (p.N : ℝ) * p.L * p.W := mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ (p.N : ℝ) * p.W * p.W := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)
      _ = (p.N:ℝ)*p.W^2 := by ring
  have hr : (∫ t, p.U (F t) ∂μ) * b ≤ 1/256 := by
    unfold b
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    refine hu'.trans ?_
    have hh := mul_le_mul_of_nonneg_left hW (show 0 ≤ (p.N:ℝ)*p.W^2 by positivity)
    linarith only [hh]
  have hq : 1/128 ≤ (∫ t, p.Q (F t) ∂μ) * a := by linarith only [ha, hi, hr]
  unfold a at hq
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)] at hq
  have hfloor : (p.levels:ℝ)^2 < 30000 * ((p.capQ:ℝ) + 1) := by
    exact_mod_cast (show p.levels^2 < 30000 * (p.capQ+1) by unfold capQ; omega)
  linarith only [hq, hfloor]

end RangeParity.Online.Params
end

noncomputable section
namespace Audit
open MeasureTheory RangeParity RangeParity.Online RangeParity.Online.Params
open _root_.Filter
set_option maxHeartbeats 1500000

variable {a w r b n : ℕ} (p : Params) (fit : 32*(p.L+1)*p.N+1 ≤ n)
  (ha : a ≤ b) (hw : w ≤ b) (hr : r ≤ p.W) (M : Machine a w r)

/-- Probability of a correct bit on the fixed, uniform experiment. -/
def successRate (e : Inputs n) (G : Machine a w r) : ℝ :=
  uniform fun z : (e.X × e.S) × e.J =>
    if (ask G (stopped e z.1.1 z.1.2) (e.query z.2)).1 =
      parity (stopped e z.1.1 z.1.2) (e.query z.2) then (1:ℝ) else 0

theorem successMean :
    p.hit (compile p ha hw hr M) = successRate (flatLaw p fit) M := by
  unfold hit accuracy successRate
  change uniform (fun z : p.Hist Unit × p.Ask => _) = _
  apply congrArg uniform
  funext z
  rcases z with ⟨⟨⟨⟨⟩,X⟩,t⟩,j⟩
  rw [stopped_eq]
  have he := congrArg Prod.fst (query_eq p ha hw hr M X (p.focal t) j)
  change ((compile p ha hw hr M).answer (MQ.plain p X) (p.focal t) (p.raw j)) =
    (ask M ((MQ.plain p X).prefix (p.focal t+1)) (p.ask j)).1 at he
  have ht := ((p.legalStream fit X j).2.2.2.2 t).trans (parity_eq _ _)
  simp only [success, decide_eq_true_eq]
  change (if ((compile p ha hw hr M).answer (MQ.plain p X) (p.focal t) (p.raw j)) =
    p.truth X t j then (1:ℝ) else 0) = _
  rw [he, ht]
  rfl

/-- Quadratic query lower bound at average error at most 1/3. The hard law
is independent of the machine. Update costs are amortized in expectation. -/
theorem flat_bounded_error (C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Inputs n,
      (∃ p : Params, Recipe C n p ∧ ∃ fit : 32*(p.L+1)*p.N+1 ≤ n, e = flatLaw p fit) ∧
      ∀ a w r : ℕ, (a:ℝ) ≤ (Real.log n)^2 → (w:ℝ) ≤ (Real.log n)^2 →
        (r:ℝ) ≤ (Real.log n)^2 →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine a w r),
        Integrable (fun t => probes e (F t)) μ →
        Integrable (fun t => updates e (F t)) μ →
        Integrable (fun t => successRate e (F t)) μ →
        (2:ℝ)/3 ≤ (∫ z, successRate e (F z) ∂μ) →
        (∫ z, updates e (F z) ∂μ) ≤ e.m * (w:ℝ)^C →
        (Real.log n / Real.log (Real.log n))^2 ≤ K * (∫ z, probes e (F z) ∂μ) := by
  have hk := quadraticConstant_pos (2*C+2)
  refine ⟨quadraticConstant (2*C+2) * 3840000, by positivity, ?_⟩
  obtain ⟨law,h⟩ := choose_recipe C
  apply eventually_atTop.mp
  filter_upwards [h] with n hn
  let p := law n
  obtain ⟨hg,_,hd,hbits⟩ := hn.2
  refine ⟨flatLaw p hg,⟨p,hn.1,hg,rfl⟩,?_⟩
  intro a w r haz hwz hrz T m μ hμ F iq iu ia he hu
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
  have eqQ : (fun t => p.Q (G t)) = (fun t => probes (flatLaw p hg) (F t)) :=
    funext (fun _ => queryMean p hg ha hw hreg _)
  have ht' : 8 * (w:ℝ)^C ≤ p.W :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hw) _) (by norm_num)).trans ht
  have hue : (∫ z, p.U (G z) ∂μ) ≤ 2 * (p.N:ℝ) * 4 * p.L * (w:ℝ)^C := by
    rw [eqU]
    apply hu.trans_eq
    change ((2*p.N*(4*p.L):ℕ):ℝ) * _ = _
    push_cast
    ring
  have eqH : (fun t => p.hit (G t)) = (fun t => successRate (flatLaw p hg) (F t)) :=
    funext (fun _ => successMean p hg ha hw hreg _)
  have hq := p.random_bounded_error μ G pair ht'
    (by rw [eqQ]; exact iq) (by rw [eqU]; exact iu) (by rw [eqH]; exact ia)
    (by rw [eqH]; exact he) hue
  rw [eqQ] at hq
  rw [mul_assoc]
  exact hd.trans (mul_le_mul_of_nonneg_left hq hk.le)

end Audit
end

#print axioms Audit.flat_bounded_error
