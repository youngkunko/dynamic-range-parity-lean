import SignedEnd

/-!
# Bounded error for dynamic butterfly path parity

The reverse simulation in V6 preserves the answer and both probe counts.
Changing variables in the uniform average therefore preserves the error rate.
-/

namespace ButterflyLB
open RangeParity Geometry Online ExposureDigits Replay MeasureTheory
open _root_.Filter
noncomputable section
set_option maxHeartbeats 1100000

variable {a w r n : ℕ} (p : Params)

/-- Probability of a correct XOR on the uniform table, stop and query. -/
def successRate (M : Machine p.B p.L a w r) : ℝ :=
  Audit.uniform fun z : (p.Table × p.Mark) × p.Coord =>
    if (ask M (p.deposits z.1.1 z.1.2) z.2).1 =
      answer (p.deposits z.1.1 z.1.2) z.2 then (1:ℝ) else 0

theorem successRate_eq (fit : 32*(p.L+1)*p.N+1 ≤ n) (M : Machine p.B p.L a w r) :
    Audit.successRate (Audit.flatLaw p fit) (translate p M) = successRate p M := by
  unfold Audit.successRate successRate
  refine Eq.trans ?_ (Moment.mean_equiv (Equiv.prodCongr (stoppedEquiv p) p.coords)
    (fun z => if (ask M (p.deposits z.1.1 z.1.2) z.2).1 =
      answer (p.deposits z.1.1 z.1.2) z.2 then (1:ℝ) else 0))
  apply congrArg Audit.uniform
  funext z
  rcases z with ⟨⟨⟨⟨⟩,X⟩,t⟩,j⟩
  change (if (Audit.ask (translate p M) (Audit.stopped (Audit.flatLaw p fit) ((),X) t)
    (p.ask j)).1 = Audit.parity (Audit.stopped (Audit.flatLaw p fit) ((),X) t)
      (p.ask j) then (1:ℝ) else 0) = _
  unfold Audit.ask
  rw [stopped_run p, answer_eq p]
  simp only [translate, simulate, decodeQuery_eq]
  rfl

/-- Distributional error at most 1/3 suffices even with four times the
usual update budget. The law precedes all machine and tape choices. -/
theorem path_bounded_error (C : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ law : ℕ → Params, ∀ᶠ n : ℕ in atTop,
      let p := law n
      Recipe C n p ∧ SizeBounds C n p ∧
      (∀ X t, (full p X).length ≤ n ∧ (∀ e ∈ full p X, e.Valid p.B p.L) ∧
        p.deposits X t <+: full p X) ∧
      ∀ a w r : ℕ, (a:ℝ) ≤ (Real.log n)^2 → (w:ℝ) ≤ (Real.log n)^2 →
        (r:ℝ) ≤ (Real.log n)^2 →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine p.B p.L a w r),
        Integrable (fun z => probes p (F z)) μ →
        Integrable (fun z => updates p (F z)) μ →
        Integrable (fun z => successRate p (F z)) μ →
        (2:ℝ)/3 ≤ (∫ z, successRate p (F z) ∂μ) →
        (∫ z, updates p (F z) ∂μ) ≤ 8*(p.N:ℝ)*p.L*(w:ℝ)^C →
        c * (Real.log n / Real.log (Real.log n))^2 ≤ ∫ z, probes p (F z) ∂μ := by
  obtain ⟨K,hK,n₀,h₀⟩ := Audit.flat_bounded_error C
  obtain ⟨law,hl⟩ := choose_recipe C
  refine ⟨K⁻¹, by positivity, law, ?_⟩
  filter_upwards [hl, size_eventually C, eventually_ge_atTop n₀] with n hn hs h₁
  obtain ⟨e,⟨p',hr',fit,hflat⟩,bound⟩ := h₀ n h₁
  have heq := recipe_unique hr' hn.1
  subst p'
  subst e
  intro p
  have hsize := hs _ hn.1
  refine ⟨hn.1,hsize,?_,?_⟩
  · intro X t
    obtain ⟨hl,hv,_,ht⟩ := legal_updates p X t
    exact ⟨hl.trans_le hsize.2.2.1,hv,ht⟩
  intro a w r ha hw hr T m μ hμ F iq iu ia he hu
  let G := fun z => translate p (F z)
  have eqQ : (fun z => Audit.probes (Audit.flatLaw p fit) (G z)) =
      (fun z => probes p (F z)) := funext fun _ => probes_eq _ _ _
  have eqU : (fun z => Audit.updates (Audit.flatLaw p fit) (G z)) =
      (fun z => updates p (F z)) := funext fun _ => update_eq _ _ _
  have eqA : (fun z => Audit.successRate (Audit.flatLaw p fit) (G z)) =
      (fun z => successRate p (F z)) := funext fun _ => successRate_eq _ _ _
  rw [inv_mul_le_iff₀ hK, ← eqQ]
  refine bound a w r ha hw hr T μ G (by rw [eqQ]; exact iq) (by rw [eqU]; exact iu)
    (by rw [eqA]; exact ia) (by rw [eqA]; exact he) ?_
  rw [eqU]
  refine hu.trans_eq ?_
  change _ = ((2*p.N*(4*p.L):ℕ):ℝ) * _
  push_cast
  ring

/-- Bounded-error counterpart of V6's `path_main`. The lower-bound
constant is chosen before the constant multiplying the logarithmic widths. -/
theorem path_bounded_error_real (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ law : ℕ → Params, ∀ A : ℝ, ∀ᶠ n : ℕ in atTop,
      let p := law n
      Recipe ⌈C⌉₊ n p ∧ SizeBounds ⌈C⌉₊ n p ∧
      (∀ X t, (full p X).length ≤ n ∧ (∀ e ∈ full p X, e.Valid p.B p.L) ∧
        p.deposits X t <+: full p X) ∧
      ∀ a w r : ℕ, 1 ≤ w → (a:ℝ) ≤ A*Real.log n → (w:ℝ) ≤ A*Real.log n →
        (r:ℝ) ≤ A*Real.log n →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine p.B p.L a w r),
        Integrable (fun z => probes p (F z)) μ →
        Integrable (fun z => updates p (F z)) μ →
        Integrable (fun z => successRate p (F z)) μ →
        (2:ℝ)/3 ≤ (∫ z, successRate p (F z) ∂μ) →
        (∫ z, updates p (F z) ∂μ) ≤ 2*(p.N:ℝ)*p.L*(w:ℝ)^C →
        c * (Real.log n / Real.log (Real.log n))^2 ≤ ∫ z, probes p (F z) ∂μ := by
  obtain ⟨c,hc,law,h⟩ := path_bounded_error ⌈C⌉₊
  refine ⟨c,hc,law,?_⟩
  intro A
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h, hlog.eventually (eventually_ge_atTop (max 0 A))] with n hn hA
  intro p
  refine ⟨hn.1,hn.2.1,hn.2.2.1,?_⟩
  intro a w r hw ha hw' hr T m μ hμ F iq iu ia he hu
  have hm : A*Real.log n ≤ (Real.log n)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hA)
      ((le_max_left _ _).trans hA)
  refine hn.2.2.2 a w r (ha.trans hm) (hw'.trans hm) (hr.trans hm)
    T μ F iq iu ia he (hu.trans ?_)
  have hpow : (w:ℝ)^C ≤ (w:ℝ)^⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hw) (Nat.le_ceil C)
  gcongr
  norm_num

end
end ButterflyLB

#print axioms ButterflyLB.path_bounded_error
#print axioms ButterflyLB.path_bounded_error_real
