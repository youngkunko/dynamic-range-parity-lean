import SignedCaps

/-!
# A signed comparison game

We retain the absolute value inside the label average. This allows the
analysis to zero out an arbitrary set of label rows without disclosing
that set or the row test to the decoder. The same records and overflow
bound as in V6 supply the communication and simulation estimates.
-/

noncomputable section
namespace RangeParityQuadratic.Butterfly
open Finset RangeParity.Moment
open scoped Classical

variable {S D A O M : Type*} {t r v : ℕ}
variable [Fintype S] [Fintype D] [Fintype A] [Fintype O] [Fintype M]
variable [Nonempty S] [Nonempty D]

theorem boundAbs (src : Fin t → S → A) (odd : Fin t → Query S D t → O)
    (W : ℕ) (hW : 4 ≤ W) (heven : Even W) (ht : Even t)
    (hv : v = W^14) (hD : Fintype.card D = W^16)
    (hM : (Fintype.card M : ℝ) ≤ 2^(r*v))
    (g : M → Batch S D t r → ℝ) (choose : (Edge A D O t → Bool) → M)
    (hg : ∀ m q, |g m q| ≤ 1) (hs : ∀ m q, g m q ≠ 0 → regular src q) :
    mean (fun x => |corr (edge src odd) (g (choose x)) x|) ≤
      (2 : ℝ)^r / (W : ℝ)^(r * (t/2)) := by
  have wp : 0 < W := by omega
  have vp : v ≠ 0 := by rw [hv]; positivity
  let f := fun m => corr (edge src odd) (g m)
  have ha := advice_bound f choose fun m =>
    moment src odd W hW heven ht hv hD (g m) (hg m) (hs m)
  apply le_of_pow_le_pow_left₀ vp (by positivity)
  refine ha.trans ?_
  rw [div_pow, ← pow_mul, ← pow_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hM (by positivity)

/-- The game bound with an arbitrary magnitude cap. The regularity indicator
is included here, so the original decoder may take values on all batches. -/
theorem protocolAbs (src : Fin t → S → A) (odd : Fin t → Query S D t → O)
    (W : ℕ) (hW : 4 ≤ W) (heven : Even W) (ht : Even t)
    (hv : v = W^14) (hD : Fintype.card D = W^16)
    (hM : (Fintype.card M : ℝ) ≤ 2^(r*v))
    (g : M → Batch S D t r → ℝ) (choose : (Edge A D O t → Bool) → M)
    (Γ : ℝ) (hΓ : 0 < Γ) (hg : ∀ m q, |g m q| ≤ Γ) :
    mean (fun x => |corr (edge src odd)
      (fun b => if regular src b then g (choose x) b else 0) x|) ≤
        Γ * ((2 : ℝ)^r / (W : ℝ)^(r * (t/2))) := by
  let norm := fun (m : M) (q : Batch S D t r) =>
    if regular src q then g m q / Γ else 0
  have hn : ∀ m q, |norm m q| ≤ 1 := by
    intro m q
    dsimp only [norm]
    split
    · rw [abs_div, abs_of_pos hΓ, div_le_iff₀ hΓ, one_mul]
      exact hg m q
    · simp
  have hs : ∀ m q, norm m q ≠ 0 → regular src q := by
    intro m q hnz
    by_contra h
    exact hnz (if_neg h)
  have h := boundAbs src odd W hW heven ht hv hD hM norm choose hn hs
  have aux : ∀ x, corr (edge src odd)
      (fun b => if regular src b then g (choose x) b else 0) x =
      Γ * corr (edge src odd) (norm (choose x)) x := by
    intro x
    unfold corr
    rw [← mean_mul]
    congr 1
    funext q
    dsimp only [norm]
    split
    · rw [← mul_assoc, mul_div_cancel₀ _ hΓ.ne']
    · simp
  simp_rw [aux, abs_mul, abs_of_pos hΓ]
  rw [mean_mul]
  exact mul_le_mul_of_nonneg_left h hΓ.le

end RangeParityQuadratic.Butterfly
end

namespace RangeParityQuadratic
open RangeParity.Moment Cancel Bridge Simulation
noncomputable section
open scoped Classical

variable {W : ℝ} {r h T : ℕ}
variable {α I : Type} [Fintype α] [Fintype I] {n : ℕ}

theorem signedFixedBatch (hW : 2 ≤ W) (hh : 1 ≤ h)
    (ht : Real.exp (2 * (T : ℝ) / W) ≤ 2)
    (K : Weights.Kernel α (1/W^24)) (qs : Fin r → Query α n T) (hs : (Good.batch qs).safe)
    (m : I → ℝ) (hm : ∀ i, 0 ≤ m i) (H : I → History α) (hk : Compatible n K m H)
    (over : I → Tape n → Bool)
    (ho : (∑ i, m i * avg (n := n) (1/W^24) (fun s => if over i s then 1 else 0)) ≤
      1 / W^(76*(r*h))) :
    (∑ i, m i * |avg (1/W^24) (output W (SignedCaps.prog K W qs (H i) h) (r*h) (over i)) -
        target (SignedCaps.prog K W qs (H i) h) (r*h)|) ≤ (2/W)^r + (2/W)^r := by
  have hw : 0 < W := by linarith
  have hp : 0 < 1 / W^24 := by positivity
  have hp' : 1 / W^24 ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < W^24)).mpr
      (by rw [one_mul]; exact one_le_pow₀ (by linarith))
  refine (simulation hW _ (fun i => SignedCaps.bounded K W qs (H i) h hs)
    (r*h) (r*T) over m hm _ ?_ ho).trans (error_terms hW hh ht le_rfl)
  have hwgt := weight_bound hp hp' (show 1 ≤ W by linarith) K (Good.batch qs) m H hm hk (r*h)
  have heq (i : I) :
      weight (1/W^24) W (SignedCaps.prog K W qs (H i) h) (r*h) [] =
      weight (1/W^24) W (program K W (Good.batch qs) (H i)) (r*h) [] :=
    funext fun _ => SignedCaps.weight_eq _ _ _ _ _ _ _ _ _ _
  simp_rw [heq]
  exact hwgt

namespace Frame
variable {J X B : Type} [Fintype J] [Fintype X]
variable (F : Frame α J X B W n (r*T)) (qs : J → B → Fin r → Query α n T)

def signedTree (h : ℕ) (j : J) (x : X) (b : B) : Program n :=
  SignedCaps.prog (F.law j).kernel W (qs j b) ((F.law j).H x) h

def signedTruth (h : ℕ) (x : X) (b : B) : ℝ :=
  target (F.signedTree qs h (F.part x) x b) (r*h)

def signedRaw (h : ℕ) (x : X) (b : B) : Tape n → ℝ :=
  output W (F.signedTree qs h (F.part x) x b) (r*h) (F.over (F.part x) x)

def signedValue (h : ℕ) (x : X) (b : B) : ℝ :=
  avg (1/W^24) (F.signedRaw qs h x b)

theorem signedRecombine (U : Frame α J X B W n (r*T))
    (qs : J → B → Fin r → Query α n T) (hqs : ∀ j b, (Good.batch (qs j b)).safe)
    (hW : 2 ≤ W) (hh : 1 ≤ h) (ht : Real.exp (2 * (T : ℝ) / W) ≤ 2)
    (ho : U.rare (r*h)) (b : B) :
    mean (fun x => |U.signedValue qs h x b - U.signedTruth qs h x b|) ≤ (2/W)^r + (2/W)^r := by
  let f := fun j x => |avg (1/W^24) (output W (U.signedTree qs h j x b) (r*h) (U.over j x))
                      - target (U.signedTree qs h j x b) (r*h)|
  change mean (fun x => f (U.part x) x) ≤ _
  rw [U.fibers f]
  calc
    _ ≤ ∑ j, U.prior j * ((2/W)^r + (2/W)^r) := by
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (U.nonneg j)
      exact signedFixedBatch hW hh ht (U.law j).kernel (qs j b) (hqs j b)
        (U.law j).m (U.law j).hm (U.law j).H (U.law j).compatible (U.over j) (ho j)
    _ = _ := by rw [← Finset.sum_mul, U.total, one_mul]

variable [Fintype B] [Nonempty B]

theorem signedLower (U : Frame α J X B W n (r*T))
    (qs : J → B → Fin r → Query α n T) (hqs : ∀ j b, (Good.batch (qs j b)).safe)
    (hW : 2 ≤ W) (hh : 1 ≤ h) (ht : Real.exp (2 * (T : ℝ) / W) ≤ 2)
    (ho : U.rare (r*h)) (f : X → B → ℝ) (hf : ∀ x b, |f x b| ≤ 1) :
    payoff f (U.signedTruth qs h) ≤ payoff f (U.signedValue qs h) + ((2/W)^r + (2/W)^r) := by
  unfold payoff
  rw [mean_comm, mean_comm (fun x b => f x b * U.signedValue qs h x b)]
  refine le_trans ?_ (le_of_eq (mean_add _ (fun _ : B => ((2/W)^r + (2/W)^r)) |>.trans
    (congrArg (_ + ·) (mean_const _))))
  apply mean_mono
  intro b
  refine le_trans ?_ (add_le_add le_rfl (U.signedRecombine qs hqs hW hh ht ho b))
  rw [← mean_add]
  refine mean_mono fun x => ?_
  have hz : f x b * (U.signedTruth qs h x b - U.signedValue qs h x b) ≤
      |U.signedValue qs h x b - U.signedTruth qs h x b| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_sub_comm (U.signedTruth qs h _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf x b)
  linarith

omit [Nonempty B] in
theorem signedSwap (f : X → B → ℝ) (h : ℕ) :
    payoff f (F.signedValue qs h) =
      avg (n := n) (1/W^24) (fun s => payoff f (fun x b => F.signedRaw qs h x b s)) := by
  unfold payoff signedValue
  simp only [avg_mean, avg_mul_left]

end Frame

end
end RangeParityQuadratic

namespace RangeParityQuadratic
noncomputable section
open RangeParity.Moment Cancel
open scoped Classical
namespace Game
open Butterfly
variable {α J S D A O : Type} [Fintype α] [Fintype J] [Fintype S] [Fintype D]
    [Fintype A] [Fintype O] {n t r W T h : ℕ}

def gated (src : Fin t → S → A) (odd : Fin t → Butterfly.Query S D t → O)
    (P : Labels A D O t → Prop) (x : Labels A D O t) (b : Batch S D t r) : ℝ :=
  if P x then test src odd x b else 0

omit [Fintype S] [Fintype D] [Fintype A] [Fintype O] in
theorem gated_bound (src : Fin t → S → A) (odd : Fin t → Butterfly.Query S D t → O)
    (P : Labels A D O t → Prop) (x : Labels A D O t) (b : Batch S D t r) :
    |gated src odd P x b| ≤ 1 := by
  unfold gated
  split
  · exact test_bound _ _ _ _
  · simp

variable [Nonempty S] [Nonempty D]
variable (src : Fin t → S → A) (odd : Fin t → Butterfly.Query S D t → O)

theorem signedPerTape (F : Trial α J S D A O t r W n (r*T))
    (qs : J → Batch S D t r → Fin r → Bridge.Query α n T)
    (hqs : ∀ j b, (Good.batch (qs j b)).safe) (P : Labels A D O t → Prop)
    (hW : 4 ≤ W) (hw : Even W) (ht : Even t) (hD : Fintype.card D = W^16)
    (pack : F.packed (r*W^14)) (h : ℕ) (s : Tape n) :
    Frame.payoff (gated src odd P) (fun x b => F.signedRaw qs h x b s) ≤
      (W:ℝ)^(75*(r*h)) * (2^r / (W:ℝ)^(r*(t/2))) := by
  have hwr : (2:ℝ) ≤ W := by exact_mod_cast (show 2 ≤ W by omega)
  have wp : (0:ℝ) < W := by linarith
  obtain ⟨enc,g,hg,he⟩ := SignedCaps.compressed_public hwr F.part
    (fun j => (F.law j).kernel) qs hqs (fun x => (F.law (F.part x)).H x) h
    (fun x => F.over (F.part x) x) s _ _ (pack s)
    (fun x => Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  have hc : (Fintype.card (Fin (2^(r*W^14))) : ℝ) ≤ 2^(r*W^14) := by simp
  have hb := protocolAbs src odd W hW hw ht rfl hD hc g enc ((W:ℝ)^(75*(r*h))) (by positivity) hg
  unfold Frame.payoff
  refine le_trans (mean_mono ?_) hb
  intro x
  by_cases hx : P x
  · refine le_trans (le_of_eq ?_) (le_abs_self _)
    unfold corr
    congr 1
    funext b
    simp only [gated, if_pos hx, test]
    rw [show g (enc x) b = F.signedRaw qs h x b s from he x b]
    split <;> ring
  · simp only [gated, if_neg hx, zero_mul, Frame.mean_const]
    exact abs_nonneg _

theorem signedAveraged (F : Trial α J S D A O t r W n (r*T))
    (qs : J → Batch S D t r → Fin r → Bridge.Query α n T)
    (hqs : ∀ j b, (Good.batch (qs j b)).safe) (P : Labels A D O t → Prop)
    (hW : 4 ≤ W) (hw : Even W) (ht : Even t) (hD : Fintype.card D = W^16)
    (pack : F.packed (r*W^14)) (h : ℕ) :
    Frame.payoff (gated src odd P) (F.signedValue qs h) ≤
      (W:ℝ)^(75*(r*h)) * (2^r / (W:ℝ)^(r*(t/2))) := by
  have hwr : (2:ℝ) ≤ W := by exact_mod_cast (show 2 ≤ W by omega)
  have wp : (0:ℝ) < W := by linarith
  have hp' : 1 / (W:ℝ)^24 ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < (W:ℝ)^24)).mpr
      (by rw [one_mul]; exact one_le_pow₀ (by linarith))
  rw [F.signedSwap, ← avg_const (n := n) (1/(W:ℝ)^24) ((W:ℝ)^(75*(r*h)) * _)]
  exact avg_mono (by positivity) hp' (signedPerTape src odd F qs hqs P hW hw ht hD pack h)

end Game
end
end RangeParityQuadratic
