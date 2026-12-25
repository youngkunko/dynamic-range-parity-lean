import SignedGame
import SignedBatch

/-!
# Finite quadratic comparison for bounded error

All label rows remain under the original uniform measure. The lower
bound uses only signed mean correlation after the individual paid cap.
-/

namespace RangeParityQuadratic
open RangeParity.Moment Good Butterfly Game
open scoped Classical
noncomputable section

variable {α J S D A O : Type} [Fintype α] [Fintype J] [Fintype S] [Fintype D]
    [Fintype A] [Fintype O] [Nonempty S] [Nonempty D]
    {n t r W T h L C M : ℕ}

private theorem safe_answer_bound {β : Type} {a d : ℕ} (H : Bridge.History β)
    (q : Bridge.Query β a d) (hs : q.safe) : |Good.answer H q| ≤ 1 := by
  induction q with
  | leaf _ => exact hs
  | skip _ ih => exact ih hs
  | @ask j _ old fresh iho ihf =>
    obtain ⟨ho,hf⟩ := hs
    cases he : H.word j with
    | none => simpa only [Good.answer, he] using iho ho
    | some v => simpa only [Good.answer, he] using ihf v (hf v)

set_option maxHeartbeats 2000000 in
/-- A signed replacement for finite_quadratic. There is no leaf-correctness
hypothesis, and a negative signed leaf is allowed even on an inexpensive query. -/
theorem signedFinite {b c : ℕ}
    (src : Fin t → S → A) (odd : Fin t → Butterfly.Query S D t → O)
    (F : Trial α J S D A O t r W n (r*T))
    (run : J → Butterfly.Query S D t → Bridge.Query α n T)
    (hsafe : ∀ j y, (run j y).safe)
    (havg : (1/4:ℝ) ≤ mean fun x => mean fun y =>
      pathSign src odd x y *
        (if (paid ((F.law (F.part x)).H x) (run (F.part x) y)).card ≤ h
         then answer ((F.law (F.part x)).H x) (run (F.part x) y) else 0))
    (hf : Dense.fibers (Butterfly.name (D := D) src) M)
    (hsmall : ((t : ℝ)*r*M) / Fintype.card (Butterfly.Query S D t) ≤ 1/4096)
    (R : F.Records (r*W^14) b c)
    (loss : Real.exp (-((((r*W^14)/W^12 : ℕ) : ℝ)+1) / 4) +
      (2:ℝ)^b / 2^(r*W^14) ≤ 1 / (W:ℝ)^(76*(r*h)))
    (hW : 4 ≤ W) (hw : Even W) (ht : Even t) (hD : Fintype.card D = W^16)
    (hr : 1 ≤ r) (hh : 1 ≤ h) (hs : 6/(W:ℝ) < (1/16:ℝ)^2)
    (hT : Real.exp (2 * (T : ℝ) / W) ≤ 2)
    (hl : 150 ≤ L) (hu : L ≤ t/2) (hb : h*L ≤ C*T + L) :
    L^2 ≤ 150*C*T := by
  have hwr : (2:ℝ) ≤ W := by exact_mod_cast (show 2 ≤ W by omega)
  have pack := F.records_packed R
  have ho := F.records_rare R (by omega) (r*h) loss
  let qs := fun j (b : Batch S D t r) (i : Fin r) => run j (b i)
  have hqs : ∀ j b, (batch (qs j b)).safe :=
    fun j b => batch_safe _ (fun i => hsafe j (b i))
  let f := fun x y => pathSign src odd x y *
    (if (paid ((F.law (F.part x)).H x) (run (F.part x) y)).card ≤ h
     then answer ((F.law (F.part x)).H x) (run (F.part x) y) else 0)
  have hunit : ∀ x y, |f x y| ≤ 1 := by
    intro x y
    have hsign (b : Bool) : |sign b| = 1 := by unfold sign; split <;> norm_num
    simp only [f, pathSign, abs_mul, Finset.abs_prod, hsign, Finset.prod_const_one, one_mul]
    split
    · exact safe_answer_bound _ _ (hsafe _ _)
    · simp
  let P := fun x => (1/8:ℝ) ≤ mean (f x)
  have hmass : (1/16:ℝ)^(r+1) ≤ Frame.payoff (gated src odd P) (F.signedTruth qs h) := by
    refine (SignedBatch.aggregate (by omega : 0 < t) hf hsmall f hunit havg).trans_eq ?_
    unfold Frame.payoff
    congr 1
    funext x
    congr 1
    funext b
    by_cases hx : P x
    · rw [if_pos hx, gated, if_pos hx, test, batch_sign, Frame.signedTruth, Frame.signedTree,
        SignedCaps.target_eq]
      by_cases hb' : regular src b
      · rw [if_pos hb', if_pos (show Dense.disjoint (name src) b from hb')]
        simp only [f, qs, Finset.prod_mul_distrib]
      · rw [if_neg hb', if_neg (show ¬ Dense.disjoint (name src) b from hb'), zero_mul]
    · rw [if_neg hx, gated, if_neg hx, zero_mul]
  have hlow := F.signedLower qs hqs hwr hh hT ho (gated src odd P) (gated_bound src odd P)
  have hupp := signedAveraged src odd F qs hqs P hW hw ht hD pack h
  exact scale hl hu hb (compare hwr hr (by norm_num : (0:ℝ) < 1/16) (by norm_num)
    hs _ (hmass.trans hlow) hupp)

end
end RangeParityQuadratic
