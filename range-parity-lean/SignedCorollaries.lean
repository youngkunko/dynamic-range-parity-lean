import SignedEnd

/-!
# Corollary 1.3 with bounded error

The queries of Corollary 1.3 may err. For stabbing the hypothesis is an average
success probability of at least 2/3 under a fixed hard law, which is weaker than
error at most 1/3 on every input. For prefix selection and range median the
hypothesis is error at most 1/3 on every legal history and query, as in the
paper's remark after Corollary 1.3.

The reductions are those of `RangeParityV6.lean`. They preserve every probe and
map a correct answer to a correct answer, so the lower bound for range parity
at average error 1/3, `Audit.flat_bounded_error`, applies.
-/

namespace Audit
open MeasureTheory

/-- The indicator of an event integrates to the probability of the event. -/
theorem integral_event {T : Type} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {S : Set T} (hS : NullMeasurableSet S μ) :
    Integrable (S.indicator fun _ => (1:ℝ)) μ ∧
    (∫ z, S.indicator (fun _ => (1:ℝ)) z ∂μ) = μ.real S := by
  obtain ⟨t,_,ht,he⟩ := hS.exists_measurable_superset_ae_eq
  have hi := indicator_ae_eq_of_ae_eq_set (f := fun _ => (1:ℝ)) he
  refine ⟨((integrable_const (1:ℝ)).indicator ht).congr hi,?_⟩
  have hl : (∫⁻ z, ENNReal.ofReal (t.indicator (fun _ => (1:ℝ)) z) ∂μ) = μ t := by
    rw [← lintegral_indicator_one ht]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ t <;> simp [hz]
  rw [← integral_congr_ae hi,integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun z => Set.indicator_nonneg (fun _ _ => zero_le_one) z)
    ((integrable_const (1:ℝ)).indicator ht).1,hl]
  exact measureReal_congr he

end Audit

namespace StabbingLB
open RangeParity.Replay MeasureTheory
open Audit (uniform)
open _root_.Filter
noncomputable section
variable {a w r n : ℕ}

/-- Probability of a correct bit on the uniform input, stop and query. -/
def successRate (e : Inputs n) (M : Machine a w r) : ℝ :=
  uniform fun z : (e.X × e.S) × e.J =>
    if (ask M (stopped e z.1.1 z.1.2) (e.query z.2)).1 =
      parity (stopped e z.1.1 z.1.2) (e.query z.2) then (1:ℝ) else 0

theorem successRate_eq (e : Audit.Inputs n) (M : Machine a w r) :
    Audit.successRate e (reduce n M) = successRate (law e) M := by
  unfold Audit.successRate successRate
  apply congrArg (@uniform ((e.X × e.S) × e.J) _)
  funext z
  change _ = if (ask M (stopped (law e) z.1.1 z.1.2) (e.query z.2)).1 =
    parity (stopped (law e) z.1.1 z.1.2) (e.query z.2) then (1:ℝ) else 0
  rw [stopped_map, ask_map, parity_map _ (e.grid z.2)]

/-- Corollary 1.3(i) at average error at most 1/3. The law precedes the
machine, its tape and the bit budgets. All its rectangles are distinct. -/
theorem stabbing_bounded_error (C A : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Inputs n,
      ∀ a w r : ℕ, 1 ≤ w → (a:ℝ) ≤ A*Real.log n → (w:ℝ) ≤ A*Real.log n →
        (r:ℝ) ≤ A*Real.log n →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine a w r),
        Integrable (fun z => probes e (F z)) μ →
        Integrable (fun z => updates e (F z)) μ →
        Integrable (fun z => successRate e (F z)) μ →
        (2:ℝ)/3 ≤ (∫ z, successRate e (F z) ∂μ) →
        (∫ z, updates e (F z) ∂μ) ≤ e.m * (w:ℝ)^C →
        c * (Real.log n / Real.log (Real.log n))^2 ≤ ∫ z, probes e (F z) ∂μ := by
  obtain ⟨K,hK,n₁,h⟩ := Audit.flat_bounded_error ⌈C⌉₊
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₂,h₂⟩ := eventually_atTop.mp (hlog.eventually (eventually_ge_atTop (max 0 A)))
  refine ⟨K⁻¹,by positivity,max n₁ n₂,?_⟩
  intro n hn
  obtain ⟨e,_,hb⟩ := h n ((le_max_left _ _).trans hn)
  have hA := h₂ n ((le_max_right _ _).trans hn)
  have hm : A*Real.log n ≤ (Real.log n)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hA)
      ((le_max_left _ _).trans hA)
  refine ⟨law e,?_⟩
  intro a w r hw ha hw' hr T m μ hμ F iq iu ia he hu
  have hq : (fun z => Audit.probes e (reduce n (F z))) = (fun z => probes (law e) (F z)) :=
    funext fun _ => probes_eq _ _
  have hup : (fun z => Audit.updates e (reduce n (F z))) = (fun z => updates (law e) (F z)) :=
    funext fun _ => updates_eq _ _
  have hs : (fun z => Audit.successRate e (reduce n (F z))) =
      (fun z => successRate (law e) (F z)) := funext fun _ => successRate_eq _ _
  rw [inv_mul_le_iff₀ hK, ← hq]
  refine hb a w r (ha.trans hm) (hw'.trans hm) (hr.trans hm) T μ (fun z => reduce n (F z))
    (by rw [hq]; exact iq) (by rw [hup]; exact iu) (by rw [hs]; exact ia)
    (by rw [hs]; exact he) ?_
  rw [hup]
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hw) (Nat.le_ceil C)

end
end StabbingLB

namespace SelectionLB
open RangeParity Replay Online MeasureTheory
open _root_.Filter
noncomputable section
set_option maxHeartbeats 1200000
variable {a w r m n : ℕ} {C tq : ℝ} {med : Bool}
  {T : Type} [MeasurableSpace T]

/-- The returned bit is the parity of an index that holds the requested rank. -/
def Correct (F : Machine a w r) (l : List Audit.Point) (i j k : ℕ) : Prop :=
  ∃ t, IsRank (applyWrites l) i j k t ∧ (ask F l i j k).1 = decide (t%2 = 1)

/-- `Guarantee` with error at most 1/3 on every legal history and valid query. -/
def BoundedGuarantee (n : ℕ) (med : Bool) (C tq : ℝ) (μ : Measure T)
    (F : T → Machine a w r) : Prop :=
  ∀ l : List Audit.Point, Legal n l →
    Integrable (fun z => work (F z) l) μ ∧
    (∫ z, work (F z) l ∂μ) ≤ l.length * (w:ℝ)^C ∧
    ∀ i j k, Valid n med i j k →
      Integrable (fun z => ((ask (F z) l i j k).2 : ℝ)) μ ∧
      (∫ z, ((ask (F z) l i j k).2 : ℝ) ∂μ) ≤ tq ∧
      NullMeasurableSet {z | Correct (F z) l i j k} μ ∧
      (2:ℝ)/3 ≤ μ.real {z | Correct (F z) l i j k}

variable (μ : Measure T) [IsProbabilityMeasure μ] (F : T → Machine a w r)

/-- An almost surely correct data structure meets the bounded-error guarantee. -/
theorem Guarantee.bounded {μ : Measure T} [IsProbabilityMeasure μ] {F : T → Machine a w r}
    (g : Guarantee n med C tq μ F) : BoundedGuarantee n med C tq μ F := by
  intro l hl
  obtain ⟨iu,hu,h⟩ := g l hl
  refine ⟨iu,hu,?_⟩
  intro i j k hk
  obtain ⟨iq,hq,he⟩ := h i j k hk
  have hs : {z | Correct (F z) l i j k} =ᵐ[μ] Set.univ :=
    eventuallyEq_univ.mpr he
  refine ⟨iq,hq,MeasurableSet.univ.nullMeasurableSet.congr hs.symm,?_⟩
  rw [measureReal_congr hs, measureReal_univ_eq_one]
  norm_num

omit [IsProbabilityMeasure μ] in
/-- `initial_history` from the update guarantee alone. The history is fixed
before the dominance inputs and before the tape is sampled. -/
theorem initial_history_of_work (hi : 4 * len m ≤ n) (hw : 2 ≤ w) (hc : 1 ≤ C)
    (g : ∀ l : List Audit.Point, Legal n l → Integrable (fun z => work (F z) l) μ ∧
      (∫ z, work (F z) l ∂μ) ≤ l.length * (w:ℝ)^C) :
    ∃ pre, Legal n pre ∧ applyWrites pre = seed m med ∧
      ∀ l : List Audit.Point, (∀ p ∈ l, Audit.inside m p) → 1 ≤ l.length →
      Integrable (fun z => (Audit.cost (reduce m med pre (F z)) l : ℝ)) μ ∧
      (∫ z, (Audit.cost (reduce m med pre (F z)) l : ℝ) ∂μ) ≤
        l.length * (w:ℝ)^(⌈C⌉₊+2) := by
  let P := fun a => Legal n a ∧ applyWrites a = seed m med
  let cost := fun a => ∫ z, work (F z) a ∂μ
  have hw' : (2:ℝ) ≤ w := by exact_mod_cast hw
  have hw1 : (1:ℝ) ≤ w := by linarith
  have hW := Real.one_le_rpow hw1 (show 0 ≤ C by linarith)
  obtain ⟨pre,hpre,hb⟩ := warm P cost _ hW (seed_exists m n med hi)
    (fun a ha => (g a ha.1).2)
  refine ⟨pre,hpre.1,hpre.2,?_⟩
  intro l hl hpos
  obtain ⟨hl',_,b,hlen,hfull,hr⟩ := writes_eq hi pre hpre.1 hpre.2 hl
  have ia := (g pre hpre.1).1
  have il := (g _ hl').1
  have ib := (g _ hfull).1
  have hinc := hb (l.map (encode m med)) b ⟨hfull,hr⟩ (by simpa using hlen)
    (by simpa using hpos)
  rw [List.length_map] at hinc
  simp only [reduced_work]
  refine ⟨il.sub' ia,?_⟩
  rw [integral_sub il ia]
  have hle := integral_mono il ib (fun z => work_mono (F z) _ b)
  refine (sub_le_sub hle le_rfl).trans (hinc.trans ?_)
  rw [mul_comm (3:ℝ),mul_assoc,pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_comm (3:ℝ)]
  have hc' : (w:ℝ)^C ≤ (w:ℝ)^⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hw1 (Nat.le_ceil C)
  exact mul_le_mul hc' (by nlinarith) (by positivity) (by positivity)

omit [IsProbabilityMeasure μ] in
/-- Uniform averaging preserves a lower bound on expectations over the tape. -/
theorem uniform_integral_ge {X : Type} [Fintype X] [Nonempty X] (f : X → T → ℝ)
    (hf : ∀ x, Integrable (f x) μ) {v : ℝ} (hb : ∀ x, v ≤ ∫ z, f x z ∂μ) :
    Integrable (fun z => Audit.uniform (fun x => f x z)) μ ∧
    v ≤ ∫ z, Audit.uniform (fun x => f x z) ∂μ := by
  unfold Audit.uniform
  constructor
  · apply Integrable.const_mul
    exact integrable_finset_sum _ fun x _ => hf x
  · rw [integral_const_mul,integral_finset_sum _ (fun x _ => hf x)]
    have hc : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [le_inv_mul_iff₀ hc, ← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x _ => hb x

/-- The reduction of `bounds` maps error 1/3 on every input to average success
at least 2/3. All costs are the actual costs of the trees. -/
theorem bounds_of_error (hi : 4 * len m ≤ n) (hw : 2 ≤ w) (hc : 1 ≤ C)
    (g : BoundedGuarantee n med C tq μ F) (e : Audit.Inputs m)
    (hx : ∀ x, ((e.points x).map Prod.fst).Nodup) :
    ∃ G : T → Audit.Machine a w r,
      Integrable (fun z => Audit.probes e (G z)) μ ∧
      Integrable (fun z => Audit.updates e (G z)) μ ∧
      Integrable (fun z => Audit.successRate e (G z)) μ ∧
      (2:ℝ)/3 ≤ (∫ z, Audit.successRate e (G z) ∂μ) ∧
      (∫ z, Audit.updates e (G z) ∂μ) ≤ e.m * (w:ℝ)^(⌈C⌉₊+2) ∧
      (∫ z, Audit.probes e (G z) ∂μ) ≤ tq := by
  letI := e.xn
  letI := e.sn
  letI := e.jn
  obtain ⟨pre,hp,hs,hwk⟩ := initial_history_of_work (med := med) μ F hi hw hc
    (fun l hl => ⟨(g l hl).1,(g l hl).2.1⟩)
  let G := fun z => reduce m med pre (F z)
  have useQ (v : (e.X × e.S) × e.J) :
      let l := Audit.stopped e v.1.1 v.1.2
      let q := e.query v.2
      Integrable (fun z => ((Audit.ask (G z) l q).2 : ℝ)) μ ∧
      (∫ z, ((Audit.ask (G z) l q).2 : ℝ) ∂μ) ≤ tq ∧
      Integrable (fun z => if (Audit.ask (G z) l q).1 = Audit.parity l q
        then (1:ℝ) else 0) μ ∧
      (2:ℝ)/3 ≤ ∫ z, (if (Audit.ask (G z) l q).1 = Audit.parity l q
        then (1:ℝ) else 0) ∂μ := by
    intro l q
    have hsub : l <+: e.points v.1.1 := List.take_prefix _ _
    have hl : ∀ p ∈ l, Audit.inside m p :=
      fun p hm => (e.legal v.1.1).2 p (hsub.subset hm)
    have hn := (hx v.1.1).sublist (List.IsPrefix.map _ hsub).sublist
    have hq : Audit.inside m q := e.grid v.2
    obtain ⟨hl',heq,_⟩ := writes_eq hi pre hp hs hl
    obtain ⟨iq,hb,hms,ha⟩ := (g _ hl').2.2 _ _ _
      (show Valid n med (start m med q) (stop m med q) (rank m med q) by
        obtain ⟨ha,hb,hc,hd,he,hf⟩ := query_valid m med q hq
        exact ⟨ha,hb.trans hi,hc,hd,he,hf⟩)
    -- Both events agree as soon as some index has the requested rank.
    have hset : {z | Correct (F z) (pre ++ l.map (encode m med)) (start m med q)
        (stop m med q) (rank m med q)} =
        {z | (Audit.ask (G z) l q).1 = Audit.parity l q} := by
      obtain ⟨z₀,t,ht,_⟩ : {z | Correct (F z) (pre ++ l.map (encode m med)) (start m med q)
          (stop m med q) (rank m med q)}.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty] at ha
        norm_num at ha
      ext z
      simp only [Set.mem_setOf_eq, G, reduced_ask]
      constructor
      · rintro ⟨u,hu,hans⟩
        rw [heq] at hu
        rw [hans]
        exact rank_correct m med l q hl hn hq _ hu
      · intro hans
        refine ⟨t,ht,?_⟩
        rw [heq] at ht
        rw [← rank_correct m med l q hl hn hq _ ht] at hans
        simpa using hans
    rw [hset] at hms ha
    have hind : (fun z => if (Audit.ask (G z) l q).1 = Audit.parity l q then (1:ℝ) else 0) =
        {z | (Audit.ask (G z) l q).1 = Audit.parity l q}.indicator (fun _ => (1:ℝ)) := by
      funext z
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
    rw [hind]
    refine ⟨?_,?_,(Audit.integral_event hms).1,?_⟩
    · simpa only [G,reduced_ask] using iq
    · simpa only [G,reduced_ask] using hb
    · exact ha.trans_eq (Audit.integral_event hms).2.symm
  have wk (x : e.X) := hwk (e.points x) (e.legal x).2 (by rw [e.length];exact e.positive)
  have iu := uniform_integral μ (fun (x : e.X) z => (Audit.cost (G z) (e.points x) : ℝ))
    (fun x => (wk x).1) (v := e.m * (w:ℝ)^(⌈C⌉₊+2))
    (fun x => by simpa only [e.length] using (wk x).2)
  have iq := uniform_integral μ (fun (v : (e.X × e.S) × e.J) z =>
      ((Audit.ask (G z) (Audit.stopped e v.1.1 v.1.2) (e.query v.2)).2 : ℝ))
    (fun v => (useQ v).1) (v := tq) (fun v => (useQ v).2.1)
  have ia := uniform_integral_ge μ (fun (v : (e.X × e.S) × e.J) z =>
      if (Audit.ask (G z) (Audit.stopped e v.1.1 v.1.2) (e.query v.2)).1 =
        Audit.parity (Audit.stopped e v.1.1 v.1.2) (e.query v.2) then (1:ℝ) else 0)
    (fun v => (useQ v).2.2.1) (fun v => (useQ v).2.2.2)
  exact ⟨G,iq.1,iu.1,ia.1,ia.2,iu.2,iq.2⟩

/-- `LowerBound` with error at most 1/3 on every legal history and query. -/
def BoundedLowerBound (med : Bool) (C A : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a w r : ℕ, 2 ≤ w →
    (a:ℝ) ≤ A*Real.log n → (w:ℝ) ≤ A*Real.log n → (r:ℝ) ≤ A*Real.log n →
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (F : T → Machine a w r) (tq : ℝ), BoundedGuarantee n med C tq μ F →
        c * (Real.log n/Real.log (Real.log n))^2 ≤ tq

theorem order_statistics_bounded_error (med : Bool) (C A : ℝ) (hc : 1 ≤ C) (hA : 0 ≤ A) :
    BoundedLowerBound med C A := by
  obtain ⟨K,hK,m₀,h⟩ := Audit.flat_bounded_error (⌈C⌉₊+2)
  have ht : Tendsto (fun m : ℕ => Real.log (m:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (5*A)))
  refine ⟨1/(25*K),by positivity,?_⟩
  filter_upwards [rescale (max m₀ m₁)] with n hn
  obtain ⟨m,hmm,hi,_,hlog,hscale⟩ := hn
  obtain ⟨e,⟨p,_,fit,he⟩,hb⟩ := h m ((le_max_left _ _).trans hmm)
  subst e
  intro a w r hw ha hw' hr T inst μ hμ F tq g
  have hsize : A*Real.log n ≤ (Real.log m)^2 := by
    have hl : 5*A ≤ Real.log m := hm₁ m ((le_max_right _ _).trans hmm)
    calc
      _ ≤ A*(5*Real.log m) := mul_le_mul_of_nonneg_left hlog hA
      _ = 5*A*Real.log m := by ring
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hl (by linarith)
  obtain ⟨G,iq,iu,ia,he,hu,hq⟩ := bounds_of_error μ F hi hw hc g _ (columns p fit)
  have hlow := hb a w r (ha.trans hsize) (hw'.trans hsize) (hr.trans hsize) T μ G iq iu ia he hu
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 25*K)]
  apply hscale.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlow.trans (mul_le_mul_of_nonneg_left hq hK.le)) (by norm_num)

/-- Corollary 1.3(ii) with error at most 1/3, even for the parity of an index
in a prefix. -/
theorem prefix_selection_bounded_error (C A : ℝ) (hc : 1 ≤ C) (hA : 0 ≤ A) :
    BoundedLowerBound false C A := order_statistics_bounded_error false C A hc hA

/-- Corollary 1.3(iii) with error at most 1/3, even for the parity of an index
of a lower median. -/
theorem range_median_bounded_error (C A : ℝ) (hc : 1 ≤ C) (hA : 0 ≤ A) :
    BoundedLowerBound true C A := order_statistics_bounded_error true C A hc hA

/-! ## Full index outputs -/

/-- `IndexGuarantee` with error at most 1/3 on every legal history and query.
The returned index is assumed to be a random variable. -/
def BoundedIndexGuarantee (n : ℕ) (med : Bool) (C tq : ℝ) (μ : Measure T)
    (F : T → IndexMachine a w r) : Prop :=
  ∀ l : List Audit.Point, Legal n l →
    Integrable (fun z => work (toParity (F z)) l) μ ∧
    (∫ z, work (toParity (F z)) l ∂μ) ≤ l.length * (w:ℝ)^C ∧
    ∀ i j k, Valid n med i j k →
      Integrable (fun z => ((indexAsk (F z) l i j k).2 : ℝ)) μ ∧
      (∫ z, ((indexAsk (F z) l i j k).2 : ℝ) ∂μ) ≤ tq ∧
      (∀ v, NullMeasurableSet {z | (indexAsk (F z) l i j k).1 = v} μ) ∧
      (2:ℝ)/3 ≤ μ.real {z | IsRank (applyWrites l) i j k (indexAsk (F z) l i j k).1}

theorem parity_bounded_guarantee {μ : Measure T} [IsProbabilityMeasure μ]
    {F : T → IndexMachine a w r} (g : BoundedIndexGuarantee n med C tq μ F) :
    BoundedGuarantee n med C tq μ (fun z => toParity (F z)) := by
  intro l hl
  obtain ⟨iu,hu,h⟩ := g l hl
  refine ⟨iu,hu,?_⟩
  intro i j k hk
  obtain ⟨iq,hq,hv,he⟩ := h i j k hk
  have hm : NullMeasurableSet {z | Correct (toParity (F z)) l i j k} μ := by
    have hs : {z | Correct (toParity (F z)) l i j k} =
        ⋃ v ∈ {v : ℕ | ∃ t, IsRank (applyWrites l) i j k t ∧
          decide (v%2 = 1) = decide (t%2 = 1)}, {z | (indexAsk (F z) l i j k).1 = v} := by
      ext z
      simp [Correct,ask_toParity]
    rw [hs]
    exact NullMeasurableSet.biUnion (Set.to_countable _) fun v _ => hv v
  refine ⟨by simpa only [ask_toParity] using iq,by simpa only [ask_toParity] using hq,hm,
    he.trans (measureReal_mono ?_)⟩
  intro z hz
  exact ⟨_,hz,by rw [ask_toParity]⟩

def BoundedIndexLowerBound (med : Bool) (C A : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a w r : ℕ, 2 ≤ w →
    (a:ℝ) ≤ A*Real.log n → (w:ℝ) ≤ A*Real.log n → (r:ℝ) ≤ A*Real.log n →
    ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
      (F : S → IndexMachine a w r) (tq : ℝ), BoundedIndexGuarantee n med C tq μ F →
        c * (Real.log n/Real.log (Real.log n))^2 ≤ tq

theorem index_bounded_error (med : Bool) (C A : ℝ) (hc : 1 ≤ C) (hA : 0 ≤ A) :
    BoundedIndexLowerBound med C A := by
  obtain ⟨c,hc',h⟩ := order_statistics_bounded_error med C A hc hA
  refine ⟨c,hc',?_⟩
  filter_upwards [h] with n hn
  intro a w r hw ha hw' hr S inst μ hμ F tq g
  exact hn a w r hw ha hw' hr S μ _ tq (parity_bounded_guarantee g)

theorem prefix_selection_index_bounded_error (C A : ℝ) (hc : 1 ≤ C) (hA : 0 ≤ A) :
    BoundedIndexLowerBound false C A := index_bounded_error false C A hc hA

theorem range_median_index_bounded_error (C A : ℝ) (hc : 1 ≤ C) (hA : 0 ≤ A) :
    BoundedIndexLowerBound true C A := index_bounded_error true C A hc hA

end
end SelectionLB

#print axioms StabbingLB.stabbing_bounded_error
#print axioms SelectionLB.prefix_selection_bounded_error
#print axioms SelectionLB.range_median_bounded_error
#print axioms SelectionLB.prefix_selection_index_bounded_error
#print axioms SelectionLB.range_median_index_bounded_error
