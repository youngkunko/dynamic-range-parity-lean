import ProgramChecks

namespace CellProbe
open RangeParity.Online MeasureTheory
open Audit (Point)
open scoped ENNReal
noncomputable section

/-- Both claims in Corollary A.2, with the same law and threshold. -/
theorem range_parity_joint_reads (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Audit.Inputs n,
      (∃ p : Params, Recipe ⌈C⌉₊ n p ∧ ∃ fit : 32*(p.L+1)*p.N+1 ≤ n, e = Audit.flatLaw p fit) ∧
      ∀ a w r : ℕ, 1 ≤ w → (a:ℝ) ≤ (Real.log n)^2 → (w:ℝ) ≤ (Real.log n)^2 →
        (r:ℝ) ≤ (Real.log n)^2 →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine Point Point (Option Bool) a w r), TailStatistics F →
        2/3 ≤ rangeCorrect e μ F →
        rangeWork e μ F ≤ ENNReal.ofReal (e.m * (w:ℝ)^C) →
        ENNReal.ofReal (5/96) < rangeSlow e μ F
          (c * (Real.log n / Real.log (Real.log n))^2) ∧
        ENNReal.ofReal ((5/96) * c * (Real.log n / Real.log (Real.log n))^2) ≤
          rangeReads e μ F := by
  obtain ⟨c,hc,n₀,h⟩ := range_parity_tail C
  refine ⟨c,hc,n₀,?_⟩
  intro n hn
  obtain ⟨e,he,hb⟩ := h n hn
  refine ⟨e,he,?_⟩
  intro a w r hw ha hw' hr T _ μ _ F hF hs hu
  have ht' := hb a w r hw ha hw' hr T μ F hF hs hu
  refine ⟨ht',?_⟩
  let u := c * (Real.log n / Real.log (Real.log n))^2
  have hu0 : 0 ≤ u := by positivity
  have ht := ht'.le
  have hle : ENNReal.ofReal u * rangeSlow e μ F u ≤ rangeReads e μ F := by
    unfold rangeSlow finishing rangeReads avg
    rw [mul_left_comm,Finset.mul_sum]
    refine mul_le_mul_left' (Finset.sum_le_sum fun v _ => ?_) _
    rw [← lintegral_indicator_const (hF.finishes _ _ _)]
    refine lintegral_mono fun z => ?_
    refine Set.indicator_apply_le' ?_ fun _ => zero_le _
    rintro ⟨t,ht,_,hk⟩
    rw [ht]
    exact ENNReal.ofReal_le_of_le_toReal (by simpa using hk.le)
  refine le_trans ?_ ((mul_le_mul_left' ht (ENNReal.ofReal u)).trans hle)
  rw [← ENNReal.ofReal_mul hu0]
  exact ENNReal.ofReal_le_ofReal (by unfold u; exact le_of_eq (by ring))

end
end CellProbe
#check CellProbe.range_parity_joint_reads
#print axioms CellProbe.range_parity_joint_reads
