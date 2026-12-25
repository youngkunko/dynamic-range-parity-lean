import SignedTail
import SignedButterfly
import Lean.Util.CollectAxioms

/-!
# Consequences of the bounded-error tail for range and path parity

The reverse simulation preserves the optional reply, the number of distinct
initial words read and the true answer on the very same input. Thus it
preserves the joint event of a correct return and a large read count.
-/

namespace ButterflyLB
open RangeParity Geometry Online ExposureDigits Replay MeasureTheory
open _root_.Filter
noncomputable section
set_option maxHeartbeats 1100000

variable {a w r n : ℕ} (p : Params)

/-- A final query that aborts contributes zero to the accuracy. -/
def lastAccuracy (M : Machine p.B p.L a w r) (R : Last p.B p.L a w r) : ℝ :=
  Audit.uniform fun z : p.Table × p.Mark => Audit.uniform fun q : p.Coord =>
    let l := p.deposits z.1 z.2
    if (finish M R l q).1 = some (answer l q) then (1:ℝ) else 0

/-- Joint probability over the uniform table, stop and query for a fixed tape. -/
def slowCorrect (M : Machine p.B p.L a w r) (R : Last p.B p.L a w r) (u : ℝ) : ℝ :=
  Audit.uniform fun z : p.Table × p.Mark => Audit.uniform fun q : p.Coord =>
    let l := p.deposits z.1 z.2
    let y := finish M R l q
    if y.1 = some (answer l q) ∧ u < (y.2:ℝ) then (1:ℝ) else 0

private theorem tail_mean_eq (fit : 32*(p.L+1)*p.N+1 ≤ n)
    (M : Machine p.B p.L a w r) (R : Last p.B p.L a w r)
    (g : Option Bool × ℕ → Bool → ℝ) :
    (Audit.uniform fun z : p.Source Unit × p.Mark => Audit.uniform fun j : p.Ask =>
      let l := Audit.stopped (Audit.flatLaw p fit) z.1 z.2
      g (Audit.finish (translate p M) (simulateLast p R) l (p.ask j))
        (Audit.parity l (p.ask j))) =
    (Audit.uniform fun z : p.Table × p.Mark => Audit.uniform fun q : p.Coord =>
      let l := p.deposits z.1 z.2
      g (finish M R l q) (answer l q)) := by
  let f := fun z : p.Table × p.Mark => fun q : p.Coord =>
    let l := p.deposits z.1 z.2
    g (finish M R l q) (answer l q)
  refine Eq.trans ?_ (Moment.mean_equiv (stoppedEquiv p) (fun z => Audit.uniform (f z)))
  apply congrArg Audit.uniform
  funext z
  rcases z with ⟨⟨⟨⟩,X⟩,t⟩
  refine Eq.trans ?_ (Moment.mean_equiv p.coords (f (X,t)))
  apply congrArg Audit.uniform
  funext j
  change g (Audit.finish (translate p M) (simulateLast p R)
    (Audit.stopped (Audit.flatLaw p fit) ((),X) t) (p.ask j))
    (Audit.parity (Audit.stopped (Audit.flatLaw p fit) ((),X) t) (p.ask j)) = _
  rw [reply_eq p, answer_eq p]

/-- With unconditional success at least 2/3, a correct return after more
than the stated number of distinct initial reads has probability > 5/96.
The full update run has length 2NL and the budget is 8NL times w^C. -/
theorem path_third_tail (C : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ law : ℕ → Params, ∀ᶠ n : ℕ in atTop,
      let p := law n
      let u := c * (Real.log n / Real.log (Real.log n))^2
      Recipe C n p ∧ SizeBounds C n p ∧
      (∀ X t, (full p X).length ≤ n ∧ (∀ e ∈ full p X, e.Valid p.B p.L) ∧
        p.deposits X t <+: full p X) ∧
      ∀ a w r : ℕ, (a:ℝ) ≤ (Real.log n)^2 → (w:ℝ) ≤ (Real.log n)^2 →
        (r:ℝ) ≤ (Real.log n)^2 →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine p.B p.L a w r) (R : T → Last p.B p.L a w r),
        Integrable (fun z => slowCorrect p (F z) (R z) u) μ →
        Integrable (fun z => lastAccuracy p (F z) (R z)) μ →
        Integrable (fun z => updates p (F z)) μ →
        (2:ℝ)/3 ≤ (∫ z, lastAccuracy p (F z) (R z) ∂μ) →
        (∫ z, updates p (F z) ∂μ) ≤ 8*(p.N:ℝ)*p.L*(w:ℝ)^C →
        (5:ℝ)/96 < ∫ z, slowCorrect p (F z) (R z) u ∂μ := by
  obtain ⟨c,hc,n₀,h₀⟩ := Audit.flat_third_tail C
  obtain ⟨law,hl⟩ := choose_recipe C
  refine ⟨c,hc,law,?_⟩
  filter_upwards [hl, size_eventually C, eventually_ge_atTop n₀] with n hn hs h₁
  obtain ⟨e,⟨p',hr',fit,hflat⟩,bound⟩ := h₀ n h₁
  have heq := recipe_unique hr' hn.1
  subst p'
  subst e
  intro p u
  have hsize := hs _ hn.1
  refine ⟨hn.1,hsize,?_,?_⟩
  · intro X t
    obtain ⟨hl,hv,_,ht⟩ := legal_updates p X t
    exact ⟨hl.trans_le hsize.2.2.1,hv,ht⟩
  intro a w r ha hw hr T m μ hμ F R iq ia iu he hu
  let G := fun z => translate p (F z)
  let S := fun z => simulateLast p (R z)
  have eqP : (fun z => Audit.slowCorrect (Audit.flatLaw p fit) (G z) (S z) u) =
      (fun z => slowCorrect p (F z) (R z) u) :=
    funext fun z => tail_mean_eq p fit (F z) (R z)
      (fun y b => if y.1 = some b ∧ u < (y.2:ℝ) then (1:ℝ) else 0)
  have eqA : (fun z => Audit.lastAccuracy (Audit.flatLaw p fit) (G z) (S z)) =
      (fun z => lastAccuracy p (F z) (R z)) :=
    funext fun z => tail_mean_eq p fit (F z) (R z)
      (fun y b => if y.1 = some b then (1:ℝ) else 0)
  have eqU : (fun z => Audit.updates (Audit.flatLaw p fit) (G z)) =
      (fun z => updates p (F z)) := funext fun _ => update_eq _ _ _
  rw [← eqP]
  refine bound a w r ha hw hr T μ G S (by rw [eqP]; exact iq)
    (by rw [eqA]; exact ia) (by rw [eqU]; exact iu) (by rw [eqA]; exact he) ?_
  rw [eqU]
  refine hu.trans_eq ?_
  change _ = ((2*p.N*(4*p.L):ℕ):ℝ) * _
  push_cast
  ring

end
end ButterflyLB

#print axioms ButterflyLB.path_third_tail

namespace Audit
open MeasureTheory RangeParity RangeParity.Online RangeParity.Moment
noncomputable section
variable {a w r n : ℕ}

/-- Distinct initial reads, including those on branches that abort. -/
def initialReads (e : Inputs n) (M : Machine a w r) (S : Last a w r) : ℝ :=
  uniform fun z : e.X × e.S => uniform fun j : e.J =>
    ((finish M S (stopped e z.1 z.2) (e.query j)).2 : ℝ)

/-- A correct answer past a deadline pays at least the deadline in initial reads. -/
theorem read_charge (e : Inputs n) (M : Machine a w r) (S : Last a w r) (u : ℝ) :
    u * slowCorrect e M S u ≤ initialReads e M S := by
  unfold slowCorrect initialReads
  change u * mean (fun z : e.X × e.S => mean (fun j : e.J => _)) ≤
             mean (fun z : e.X × e.S => mean (fun j : e.J => _))
  rw [← mean_mul]
  apply mean_mono
  intro z
  rw [← mean_mul]
  apply mean_mono
  intro j
  dsimp only
  split
  · rename_i h
    rw [mul_one]
    exact h.2.le
  · rw [mul_zero]
    exact Nat.cast_nonneg _

/-- The tail bound yields the quadratic expectation even for an abortable final tree.
Its cost statistic counts distinct initial reads, including reads on aborts. -/
theorem flat_abort_reads (C : ℕ) :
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
        Integrable (fun t => initialReads e (F t) (S t)) μ →
        (2:ℝ)/3 ≤ (∫ z, lastAccuracy e (F z) (S z) ∂μ) →
        (∫ z, updates e (F z) ∂μ) ≤ e.m * (w:ℝ)^C →
        u * (5/96) ≤ ∫ z, initialReads e (F z) (S z) ∂μ := by
  obtain ⟨c,hc,n₀,h⟩ := flat_third_tail C
  refine ⟨c,hc,n₀,?_⟩
  intro n hn
  obtain ⟨e,he,ht⟩ := h n hn
  refine ⟨e,he,?_⟩
  intro u a w r ha hw hr T m μ hμ F S it ia iu ir hs hu
  have ht' := ht a w r ha hw hr T μ F S it ia iu hs hu
  have hu' : 0 ≤ u := mul_nonneg hc.le (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left ht'.le hu').trans ?_
  rw [← integral_const_mul]
  exact integral_mono (it.const_mul u) ir (fun z => read_charge e (F z) (S z) u)

end
end Audit

#print axioms Audit.flat_abort_reads

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let ok := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, ds) in [
      (``ButterflyLB.path_third_tail, [``ButterflyLB.reply_eq, ``ButterflyLB.answer_eq,
        ``ButterflyLB.update_eq]),
      (``Audit.flat_abort_reads, [``Audit.read_charge])] do
    let (_, st) := ((CollectAxioms.collect name).run env).run {}
    unless st.axioms.size == ok.size && st.axioms.all (fun a => ok.contains a) do
      throwError "Unexpected axioms for {name}"
    for d in ds ++ [``Audit.flat_third_tail, ``RangeParityQuadratic.signedFinite,
        ``RangeParity.Online.Params.deterministic_signed_tail] do
      unless st.visited.contains d do throwError "Missing {d} in {name}"
    for d in [``Audit.flat_tail, ``Audit.flat_lower_bound, ``RangeParityQuadratic.finite_quadratic] do
      if st.visited.contains d then throwError "Unexpected {d} in {name}"
    logInfo m!"PASS consequence {name} | {st.axioms}"

#check ButterflyLB.path_third_tail
#check Audit.flat_abort_reads
