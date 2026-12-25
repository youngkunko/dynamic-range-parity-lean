import RangeParityV6

/-!
# Signed regular batch sums

The sums over subsets retain the normalization of the entire query space.
Deletion of a single vertex has an exact recurrence for signed weights.
At step k we simultaneously control the ratio of successive sums and
the effect of deleting one neighborhood.
-/

namespace RangeParityQuadratic.SignedBatch
open Finset RangeParity.Moment
open scoped Classical
noncomputable section

variable {Q V : Type} [Fintype Q] {t M r : ℕ}

private def neighbors (g : Fin t → Q → V) (x : Q) : Finset Q :=
  univ.biUnion (fun i => univ.filter fun y => g i y = g i x)

private theorem mem_nbr (g : Fin t → Q → V) (x y : Q) :
    x ∈ neighbors g y ↔ ∃ i, g i x = g i y := by
  simp [neighbors]

private theorem size_nbr {g : Fin t → Q → V} (hf : Dense.fibers g M) (x : Q) :
    (neighbors g x).card ≤ t*M := by
  unfold neighbors
  refine card_biUnion_le.trans ?_
  exact (sum_le_card_nsmul _ _ M fun i _ => hf i x).trans_eq (by simp)

private def part (g : Fin t → Q → V) (w : Q → ℝ) : ℕ → Finset Q → ℝ
  | 0, _ => 1
  | k+1, S => ∑ x ∈ S, w x * part g w k (S \ neighbors g x)

private def splitFirst (Q : Type) (k : ℕ) : (Fin (k+1) → Q) ≃ Q × (Fin k → Q) where
  toFun v := (v 0, fun i => v i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv v := by funext i; cases i using Fin.cases <;> simp
  right_inv z := by simp

private theorem valid_cons {k : ℕ} (g : Fin t → Q → V) (S : Finset Q)
    (x : Q) (b : Fin k → Q) :
    (Dense.disjoint g (Fin.cons x b) ∧ ∀ j, (Fin.cons x b : Fin (k+1) → Q) j ∈ S) ↔
      x ∈ S ∧ Dense.disjoint g b ∧ ∀ j, b j ∈ S \ neighbors g x := by
  constructor
  · rintro ⟨hd,hs⟩
    refine ⟨by simpa using hs 0, ?_, ?_⟩
    · intro i j l he
      apply Fin.succ_injective k
      apply hd i
      simpa only [Fin.cons_succ] using he
    · intro j
      refine mem_sdiff.mpr ⟨by simpa only [Fin.cons_succ] using hs j.succ, ?_⟩
      intro h
      obtain ⟨i,he⟩ := (mem_nbr g _ _).mp h
      exact Fin.succ_ne_zero j (hd i (by simpa only [Fin.cons_zero,Fin.cons_succ] using he))
  · rintro ⟨hx,hd,hs⟩
    have hn (i : Fin t) (j : Fin k) : g i (b j) ≠ g i x :=
      fun h => (mem_sdiff.mp (hs j)).2 ((mem_nbr g _ _).mpr ⟨i,h⟩)
    constructor
    · intro i j l he
      cases j using Fin.cases <;> cases l using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ] at he
      · rfl
      · exact (hn i _ he.symm).elim
      · exact (hn i _ he).elim
      · exact congrArg Fin.succ (hd i he)
    · intro j
      cases j using Fin.cases
      · simpa only [Fin.cons_zero] using hx
      · rename_i a; simpa only [Fin.cons_succ] using (mem_sdiff.mp (hs a)).1

private theorem part_spec (g : Fin t → Q → V) (w : Q → ℝ) (k : ℕ) (S : Finset Q) :
    part g w k S = ∑ b : Fin k → Q, if Dense.disjoint g b ∧ ∀ i, b i ∈ S
        then ∏ i, w (b i) else 0 := by
  induction k generalizing S with
  | zero =>
    have hd (b : Fin 0 → Q) : Dense.disjoint g b := fun _ i => Fin.elim0 i
    simp [part,hd]
  | succ k ih =>
    let e := splitFirst Q k
    let F := fun b : Fin (k+1) → Q =>
      if Dense.disjoint g b ∧ ∀ j, b j ∈ S then ∏ i, w (b i) else 0
    have he : ∑ b, F b = ∑ z : Q × (Fin k → Q), F (Fin.cons z.1 z.2) :=
      (Fintype.sum_equiv e.symm _ F (by intro z; rfl)).symm
    change part g w (k+1) S = ∑ b, F b
    have hfull (G : Q → ℝ) : ∑ x ∈ S, G x = ∑ x, if x ∈ S then G x else 0 := by
      rw [sum_ite_mem,univ_inter]
    rw [he, Fintype.sum_prod_type,part,hfull]
    refine sum_congr rfl fun x _ => ?_
    rw [ih,mul_sum]
    by_cases hx : x ∈ S
    · rw [if_pos hx]
      refine sum_congr rfl fun b _ => ?_
      simp only [F,valid_cons,hx,true_and,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_ite,mul_zero]
    · simp [F,valid_cons,hx]

private theorem step_erase (ht : 0 < t) (g : Fin t → Q → V) (w : Q → ℝ)
    (k : ℕ) (S : Finset Q) (y : Q) (hy : y ∈ S) :
    part g w (k+1) S - part g w (k+1) (S.erase y) =
      ((k:ℝ)+1) * w y * part g w k (S \ neighbors g y) := by
  induction k generalizing S with
  | zero =>
    simp only [part,mul_one,Nat.cast_zero,zero_add,one_mul]
    linarith only [add_sum_erase S w hy]
  | succ k ih =>
    let a := ((k:ℝ)+1) * w y
    have he (x : Q) (hx : x ∈ S.erase y) :
        w x * part g w (k+1) (S \ neighbors g x) -
        w x * part g w (k+1) (S.erase y \ neighbors g x) =
        a * (if x ∈ S \ neighbors g y then
          w x * part g w k ((S \ neighbors g y) \ neighbors g x) else 0) := by
      have hers : S.erase y \ neighbors g x = (S \ neighbors g x).erase y := by
        ext z; simp [and_assoc]
      rw [hers,← mul_sub]
      by_cases h : y ∈ S \ neighbors g x
      · have h' : x ∉ neighbors g y := by
          intro h'
          obtain ⟨i,hv⟩ := (mem_nbr g _ _).mp h'
          exact (mem_sdiff.mp h).2 ((mem_nbr g _ _).mpr ⟨i,hv.symm⟩)
        have hswap : (S \ neighbors g x) \ neighbors g y =
            (S \ neighbors g y) \ neighbors g x := by
          ext z; simp [and_comm,and_left_comm,and_assoc]
        rw [ih _ h,hswap]
        rw [if_pos (mem_sdiff.mpr ⟨(mem_erase.mp hx).2,h'⟩)]
        dsimp [a]; ring
      · have h' : x ∉ S \ neighbors g y := by
          intro h'
          apply h
          refine mem_sdiff.mpr ⟨hy,?_⟩
          intro hp
          obtain ⟨i,hv⟩ := (mem_nbr g _ _).mp hp
          exact (mem_sdiff.mp h').2 ((mem_nbr g _ _).mpr ⟨i,hv.symm⟩)
        rw [erase_eq_of_notMem h,sub_self,if_neg h',mul_zero,mul_zero]
    have hfilter : (S.erase y).filter (fun x => x ∈ S \ neighbors g y) =
        S \ neighbors g y := by
      ext x
      rw [mem_filter,and_iff_right_iff_imp]
      intro hx
      refine mem_erase.mpr ⟨?_,(mem_sdiff.mp hx).1⟩
      rintro rfl
      exact (mem_sdiff.mp hx).2 ((mem_nbr g _ _).mpr ⟨⟨0,ht⟩,rfl⟩)
    rw [part,part,← add_sum_erase _ _ hy,add_sub_assoc,← sum_sub_distrib]
    rw [sum_congr rfl he,← mul_sum,← sum_filter,hfilter,← part]
    dsimp [a]
    push_cast
    ring


omit [Fintype Q] in
private theorem telescope (P : Finset Q → ℝ) (S : Finset Q) (d : ℕ)
    (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ U : Finset Q, U.card ≤ d → ∀ y ∈ S \ U,
      |P (S \ U) - P ((S \ U).erase y)| ≤ c)
    (D : Finset Q) (hd : D.card ≤ d) :
    |P S - P (S \ D)| ≤ D.card * c := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert y U hne ih =>
    rw [card_insert_of_notMem hne] at hd ⊢
    have hu : U.card ≤ d := by omega
    have he : S \ insert y U = (S \ U).erase y := by
      ext x
      simp [and_left_comm]
    have hz : |P (S \ U) - P ((S \ U).erase y)| ≤ c := by
      by_cases hy : y ∈ S \ U
      · exact h U hu y hy
      · rwa [erase_eq_of_notMem hy,sub_self,abs_zero]
    rw [he,Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ (P (S \ U)) _).trans (add_le_add (ih hu) hz)

private def room (r d k : ℕ) (S : Finset Q) :=
  Fintype.card Q + k*d ≤ S.card + r*d

private theorem slack {d k : ℕ} {S : Finset Q} (h : room r d (k+1) S) : room r d k S := by
  unfold room at *
  rw [Nat.succ_mul] at h
  omega

private theorem reduce {d k : ℕ} {S U : Finset Q} (h : room r d (k+1) S)
    (hu : U.card ≤ d) : room r d k (S \ U) := by
  unfold room at *
  rw [Nat.succ_mul] at h
  have h₀ : S.card ≤ (S \ U).card + U.card := card_le_card_sdiff_add_card
  omega

private theorem mass_lower {d k : ℕ} {w : Q → ℝ} {S : Finset Q}
    (hw : ∀ x, |w x| ≤ (Fintype.card Q : ℝ)⁻¹) (hm : 1/8 ≤ ∑ x, w x)
    (hs : room r d k S) (hsmall : ((r*d:ℕ):ℝ)*(Fintype.card Q : ℝ)⁻¹ ≤ 1/4096) :
    3/32 ≤ ∑ x ∈ S, w x := by
  have hc : (univ \ S).card ≤ r*d := by
    have h := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ] at h
    unfold room at hs
    omega
  have hb : ∑ x ∈ univ \ S, w x ≤ 1/4096 := by
    calc
      _ ≤ ∑ _x ∈ univ \ S, (Fintype.card Q : ℝ)⁻¹ :=
        sum_le_sum fun x _ => (le_abs_self _).trans (hw x)
      _ = ((univ \ S).card : ℝ) * (Fintype.card Q : ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans hsmall
  linarith only [sum_sdiff (subset_univ S) (f := w), hm, hb]

private def stable (g : Fin t → Q → V) (w : Q → ℝ) (r d k : ℕ) :=
  ∀ (S : Finset Q), room r d (k+1) S → ∀ D : Finset Q, D.card ≤ d →
    |part g w k S - part g w k (S \ D)| ≤ part g w k S / 32

private theorem growth {g : Fin t → Q → V} {w : Q → ℝ} {k : ℕ}
    (hf : Dense.fibers g M)
    (hw : ∀ x, |w x| ≤ (Fintype.card Q : ℝ)⁻¹) (hm : 1/8 ≤ ∑ x, w x)
    (hsmall : ((r*(t*M):ℕ):ℝ)*(Fintype.card Q : ℝ)⁻¹ ≤ 1/4096)
    (hb : stable g w r (t*M) k)
    (S : Finset Q) (hs : room r (t*M) (k+1) S) (hp : 0 ≤ part g w k S) :
    part g w k S / 16 ≤ part g w (k+1) S := by
  let a := part g w k S
  have ha : 0 ≤ a := hp
  have hi (x : Q) :
      w x * a - (Fintype.card Q : ℝ)⁻¹ * (a/32) ≤
      w x * part g w k (S \ neighbors g x) := by
    rw [sub_le_comm,← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hw x) (hb S hs _ (size_nbr hf x))
      (abs_nonneg _) (by positivity)
  have he := sum_le_sum (s := S) (fun x _ => hi x)
  rw [sum_sub_distrib,← sum_mul,sum_const,nsmul_eq_mul,← part] at he
  have hsum := mass_lower hw hm hs hsmall
  have hc : (S.card:ℝ) * (Fintype.card Q : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ S) (by positivity)
  change a/16 ≤ _
  linarith only [he, mul_le_mul_of_nonneg_right hsum ha,
    mul_le_mul_of_nonneg_right hc ha]

private theorem half_step {g : Fin t → Q → V} {w : Q → ℝ} {k d : ℕ}
    (hb : stable g w r d k) (S : Finset Q) (hs : room r d (k+1) S)
    (U : Finset Q) (hu : U.card ≤ d) :
    |part g w k (S \ U)| ≤ 2 * part g w k S := by
  have h := abs_le.mp (hb S hs U hu)
  apply abs_le.mpr
  constructor <;> linarith only [h.1,h.2]

private theorem stability_step {g : Fin t → Q → V} {w : Q → ℝ} {k : ℕ}
    (ht : 0 < t) (hf : Dense.fibers g M)
    (hw : ∀ x, |w x| ≤ (Fintype.card Q : ℝ)⁻¹)
    (hsmall : ((r*(t*M):ℕ):ℝ)*(Fintype.card Q : ℝ)⁻¹ ≤ 1/4096)
    (hk : k+1 ≤ r)
    (hp : ∀ S : Finset Q, room r (t*M) k S → 0 ≤ part g w k S)
    (hb : stable g w r (t*M) k)
    (hg : ∀ S : Finset Q, room r (t*M) (k+1) S →
      part g w k S / 16 ≤ part g w (k+1) S) :
    stable g w r (t*M) (k+1) := by
  intro S hs D hd
  have hpS := hp S (slack (slack hs))
  let c := ((k:ℝ)+1)*(Fintype.card Q : ℝ)⁻¹*(4*part g w k S)
  have hc : 0 ≤ c := by unfold c; positivity
  have h (U : Finset Q) (hu : U.card ≤ t*M) (y : Q) (hy : y ∈ S \ U) :
      |part g w (k+1) (S \ U) - part g w (k+1) ((S \ U).erase y)| ≤ c := by
    rw [step_erase ht g w k _ _ hy,abs_mul,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ (k:ℝ)+1)]
    have h₁ := half_step hb S (slack hs) U hu
    have h₂ := half_step hb (S \ U) (reduce hs hu) (neighbors g y) (size_nbr hf _)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hw y) (by positivity))
      ?_ (abs_nonneg _) (by positivity)
    linarith only [h₂, h₁, le_abs_self (part g w k (S \ U))]
  refine (telescope _ S (t*M) c hc h D hd).trans ?_
  have hmul : (D.card:ℝ)*((k:ℝ)+1) ≤ ((r*(t*M):ℕ):ℝ) := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_le_mul hk hd
  have hcoeff := (mul_le_mul_of_nonneg_right hmul
    (by positivity : 0 ≤ (Fintype.card Q : ℝ)⁻¹)).trans hsmall
  unfold c
  linarith only [mul_le_mul_of_nonneg_right hcoeff hpS,hg S (slack hs),hpS]

private theorem control {g : Fin t → Q → V} {w : Q → ℝ} (ht : 0 < t)
    (hf : Dense.fibers g M)
    (hw : ∀ x, |w x| ≤ (Fintype.card Q : ℝ)⁻¹) (hm : 1/8 ≤ ∑ x, w x)
    (hsmall : ((r*(t*M):ℕ):ℝ)*(Fintype.card Q : ℝ)⁻¹ ≤ 1/4096)
    (k : ℕ) (hk : k ≤ r) :
    (∀ S : Finset Q, room r (t*M) k S → (1/16:ℝ)^k ≤ part g w k S) ∧
    stable g w r (t*M) k := by
  induction k with
  | zero =>
    constructor
    · intro S _
      simp [part]
    · intro S _ D _
      norm_num [part]
  | succ k ih =>
    obtain ⟨hl,hb⟩ := ih (by omega)
    have hp (S : Finset Q) (hs : room r (t*M) k S) : 0 ≤ part g w k S :=
      (by positivity : 0 ≤ (1/16:ℝ)^k).trans (hl S hs)
    have hg (S : Finset Q) (hs : room r (t*M) (k+1) S) :=
      growth hf hw hm hsmall hb S hs (hp S (slack hs))
    refine ⟨?_,stability_step ht hf hw hsmall hk hp hb hg⟩
    intro S hs
    rw [pow_succ]
    linarith only [hg S hs,hl S (slack hs)]

/-- A fixed row of signed scores with positive bias retains exponential
correlation on regular batches, using the unconditioned uniform law. -/
theorem row [Nonempty Q] {g : Fin t → Q → V} (ht : 0 < t) (hf : Dense.fibers g M)
    (hsmall : ((t : ℝ)*r*M) / Fintype.card Q ≤ 1/4096)
    (f : Q → ℝ) (hunit : ∀ y, |f y| ≤ 1) (hm : 1/8 ≤ mean f) :
    (1/16:ℝ)^r ≤ mean (fun b : Fin r → Q =>
       if Dense.disjoint g b then ∏ j, f (b j) else 0) := by
  let w := fun x => (Fintype.card Q : ℝ)⁻¹ * f x
  have hw (x : Q) : |w x| ≤ (Fintype.card Q : ℝ)⁻¹ := by
    rw [show w x = _ * f x from rfl,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ (Fintype.card Q : ℝ)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (hunit x)
  have hm' : 1/8 ≤ ∑ x, w x := by
    simpa only [w, ← mul_sum,mean] using hm
  have hs : ((r*(t*M):ℕ):ℝ)*(Fintype.card Q : ℝ)⁻¹ ≤ 1/4096 := by
    rw [div_eq_mul_inv] at hsmall
    push_cast
    convert hsmall using 1
    ring
  have hc := (control ht hf hw hm' hs r le_rfl).1 univ (by simp [room])
  rw [part_spec] at hc
  simpa only [mem_univ, implies_true, and_true, w, prod_mul_distrib,
    prod_const, card_univ, Fintype.card_fin, mean, Fintype.card_fun,
    Nat.cast_pow, inv_pow, mul_sum, mul_ite, mul_zero] using hc

/-- Mask the test on rows below the threshold. The original unconditional
expectation is retained. -/
theorem aggregate [Nonempty Q] {X : Type} [Fintype X] [Nonempty X]
    {g : Fin t → Q → V} (ht : 0 < t) (hf : Dense.fibers g M)
    (hsmall : ((t : ℝ)*r*M) / Fintype.card Q ≤ 1/4096)
    (f : X → Q → ℝ) (hunit : ∀ x y, |f x y| ≤ 1)
    (hm : 1/4 ≤ mean fun x => mean (f x)) :
    (1/16:ℝ)^(r+1) ≤ mean (fun x => mean (fun b : Fin r → Q =>
       if (1/8:ℝ) ≤ mean (f x) then (if Dense.disjoint g b then ∏ j, f x (b j) else 0) else 0)) := by
  let a := (1/16:ℝ)^r
  let score (x : X) := mean (fun b : Fin r → Q =>
       if (1/8:ℝ) ≤ mean (f x) then (if Dense.disjoint g b then ∏ j, f x (b j) else 0) else 0)
  have ha : 0 ≤ a := by unfold a; positivity
  have hrow (x : X) : a * mean (f x) ≤ a * (1/8) + score x := by
    by_cases h : 1/8 ≤ mean (f x)
    · have hm1 : mean (f x) ≤ 1 :=
        (mean_mono (fun y => (le_abs_self _).trans (hunit x y))).trans
          (Frame.mean_const 1).le
      have hs : a ≤ score x := by
        simpa only [score,if_pos h] using row ht hf hsmall _ (hunit x) h
      exact (mul_le_of_le_one_right ha hm1).trans <|
        le_add_of_nonneg_of_le (by positivity) hs
    · have hz : score x = 0 := by simp only [score,if_neg h,Frame.mean_const]
      rw [hz,add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) ha
  have h := mean_mono hrow
  rw [mean_mul, Frame.mean_add, Frame.mean_const] at h
  rw [pow_succ]
  change a * (1/16) ≤ mean (fun x => score x)
  linarith only [h, mul_le_mul_of_nonneg_left hm ha, ha]

end
end RangeParityQuadratic.SignedBatch
