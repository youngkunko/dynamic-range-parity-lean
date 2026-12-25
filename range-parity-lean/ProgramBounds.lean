import Programs
import SignedCorollaries
import SignedTail
import SignedButterfly

/-!
# The lower bounds for arbitrary programs

The theorems below repeat the bounded-error results for the programs of
`Programs.lean`. A program need not halt, and `Statistics` or `TailStatistics` replaces every
integrability hypothesis. It holds whenever the single steps are random
variables, by `Randomized.statistics`. Costs take values in [0,∞], and a run that does not
halt has infinite cost. A query that does not halt counts as an error.
-/

namespace CellProbe
open RangeParity RangeParity.Replay RangeParity.Online MeasureTheory
open RangeParity.Geometry (Deposit)
open Audit (Word Mem Point)
open scoped ENNReal
open _root_.Filter
noncomputable section
set_option maxHeartbeats 1200000

variable {a w r n : ℕ} {T : Type} [MeasurableSpace T]

private theorem two_thirds {x : ℝ≥0∞} (h : 2/3 ≤ x) (hx : x ≠ ⊤) : (2:ℝ)/3 ≤ x.toReal := by
  have := ENNReal.toReal_mono hx h
  simpa using this

private theorem accuracy_ne_top {U Q R V : Type} [Fintype V] [Nonempty V] (μ : Measure T)
    [IsProbabilityMeasure μ] (F : T → Machine U Q R a w r) (l : V → List U) (q : V → Q)
    (ok : V → R → Prop) : accuracy μ F l q ok ≠ ⊤ :=
  ((avg_le fun _ => prob_le_one).trans_lt ENNReal.one_lt_top).ne

private theorem finishing_ne_top {U Q V : Type} [Fintype V] [Nonempty V] (μ : Measure T)
    [IsProbabilityMeasure μ] (F : T → Machine U Q (Option Bool) a w r) (l : V → List U)
    (q : V → Q) (ok : V → Option Bool → ℕ → Prop) : finishing μ F l q ok ≠ ⊤ :=
  ((avg_le fun _ => prob_le_one).trans_lt ENNReal.one_lt_top).ne

private theorem rpow_ceil (C : ℝ) (hw : 1 ≤ w) : (w:ℝ)^C ≤ (w:ℝ)^⌈C⌉₊ := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hw) (Nat.le_ceil C)

/-! ## Range parity -/

def toRange (M : Machine Point Point Bool a w r) : Audit.Machine a w r where
  initial := M.initial
  register := M.register
  insert s p := (M.update s p).compile s
  query s q := (M.query s q).compile false

/-- The three statistics of a data structure under a hard law for range parity. -/
def rangeWork (e : Audit.Inputs n) (μ : Measure T) {R : Type}
    (F : T → Machine Point Point R a w r) : ℝ≥0∞ := expectedWork μ F e.points

def rangeQuery (e : Audit.Inputs n) (μ : Measure T) {R : Type}
    (F : T → Machine Point Point R a w r) : ℝ≥0∞ :=
  expectedQuery μ F (fun v : (e.X × e.S) × e.J => Audit.stopped e v.1.1 v.1.2)
    (fun v => e.query v.2)

def rangeAccuracy (e : Audit.Inputs n) (μ : Measure T)
    (F : T → Machine Point Point Bool a w r) : ℝ≥0∞ :=
  accuracy μ F (fun v : (e.X × e.S) × e.J => Audit.stopped e v.1.1 v.1.2)
    (fun v => e.query v.2)
    (fun v b => b = Audit.parity (Audit.stopped e v.1.1 v.1.2) (e.query v.2))

/-- Corollary 1.2 for arbitrary programs. -/
theorem range_parity (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Audit.Inputs n,
      (∃ p : Params, Recipe ⌈C⌉₊ n p ∧ ∃ fit : 32*(p.L+1)*p.N+1 ≤ n, e = Audit.flatLaw p fit) ∧
      ∀ a w r : ℕ, 1 ≤ w → (a:ℝ) ≤ (Real.log n)^2 → (w:ℝ) ≤ (Real.log n)^2 →
        (r:ℝ) ≤ (Real.log n)^2 →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine Point Point Bool a w r), Statistics F →
        2/3 ≤ rangeAccuracy e μ F →
        rangeWork e μ F ≤ ENNReal.ofReal (e.m * (w:ℝ)^C) →
        ENNReal.ofReal (c * (Real.log n / Real.log (Real.log n))^2) ≤ rangeQuery e μ F := by
  obtain ⟨K,hK,n₀,h⟩ := Audit.flat_bounded_error ⌈C⌉₊
  refine ⟨K⁻¹,by positivity,n₀,?_⟩
  intro n hn
  obtain ⟨e,he,hb⟩ := h n hn
  refine ⟨e,he,?_⟩
  intro a w r hw ha hw' hr T _ μ _ F hF hs hu
  by_cases hq : rangeQuery e μ F = ⊤
  · rw [hq]
    exact le_top
  letI := e.xn
  letI := e.sn
  letI := e.jn
  have hu' : rangeWork e μ F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  obtain ⟨⟨iu,eu⟩,⟨iq,eq⟩,⟨ia,ea⟩⟩ := transfer μ hF e.points
    (fun v : (e.X × e.S) × e.J => Audit.stopped e v.1.1 v.1.2) (fun v => e.query v.2)
    (fun v b => b = Audit.parity (Audit.stopped e v.1.1 v.1.2) (e.query v.2)) false hu' hq
  refine ENNReal.ofReal_le_of_le_toReal ?_
  rw [inv_mul_le_iff₀ hK]
  refine (hb a w r ha hw' hr T μ (fun z => toRange (F z)) iq iu ia ?_ ?_).trans_eq
    (congrArg (K * ·) eq)
  · exact (two_thirds hs (accuracy_ne_top μ F _ _ _)).trans_eq ea.symm
  · refine eu.trans_le ((ENNReal.toReal_le_of_le_ofReal (by positivity) hu).trans ?_)
    exact mul_le_mul_of_nonneg_left (rpow_ceil C hw) (Nat.cast_nonneg _)

/-- Error at most 1/3, amortized update cost at most w^C and expected query cost
at most tq on every list of at most n distinct points and every query. -/
def RangeGuarantee (n : ℕ) (C : ℝ) (tq : ℝ≥0∞) (μ : Measure T)
    (F : T → Machine Point Point Bool a w r) : Prop :=
  ∀ l : List Point, l.length ≤ n → l.Nodup → (∀ p ∈ l, Audit.inside n p) →
    (∫⁻ z, work (F z) l ∂μ) ≤ ENNReal.ofReal (l.length * (w:ℝ)^C) ∧
    ∀ q, Audit.inside n q →
      (∫⁻ z, queryWork (F z) l q ∂μ) ≤ tq ∧
      2/3 ≤ μ {z | Answers (F z) l q fun b => b = Audit.parity l q}

/-- Corollary 1.2 with error at most 1/3 on every input. The statement does not
mention a hard law. -/
theorem range_parity_every_input (C A : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a w r : ℕ, 1 ≤ w →
      (a:ℝ) ≤ A*Real.log n → (w:ℝ) ≤ A*Real.log n → (r:ℝ) ≤ A*Real.log n →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine Point Point Bool a w r) (tq : ℝ≥0∞), Statistics F →
        RangeGuarantee n C tq μ F →
        ENNReal.ofReal (c * (Real.log n / Real.log (Real.log n))^2) ≤ tq := by
  obtain ⟨c,hc,n₀,h⟩ := range_parity C
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop n₀,
    hlog.eventually (eventually_ge_atTop (max 0 A))] with n hn hA
  obtain ⟨e,_,hb⟩ := h n hn
  intro a w r hw ha hw' hr T _ μ _ F tq hF g
  letI := e.xn
  letI := e.sn
  letI := e.jn
  have hA' : A*Real.log n ≤ (Real.log n)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hA) ((le_max_left _ _).trans hA)
  have hm : e.m ≤ n := (Nat.le_succ _).trans e.fits
  have hs (v : (e.X × e.S) × e.J) := (g (Audit.stopped e v.1.1 v.1.2)
    (((List.take_prefix _ _).length_le.trans_eq (e.length v.1.1)).trans hm)
    ((e.legal v.1.1).1.sublist (List.take_prefix _ _).sublist)
    (fun p hp => (e.legal v.1.1).2 p ((List.take_prefix _ _).subset hp))).2 _ (e.grid v.2)
  refine (hb a w r hw (ha.trans hA') (hw'.trans hA') (hr.trans hA') T μ F hF
    (le_avg fun v => (hs v).2) ?_).trans (avg_le fun v => (hs v).1)
  refine avg_le fun x => ?_
  have := (g (e.points x) ((e.length x).trans_le hm) (e.legal x).1 (e.legal x).2).1
  rwa [e.length] at this

/-! ## Range parity with an abortable query -/

def toRangeUpdates (M : Machine Point Point (Option Bool) a w r) : Audit.Machine a w r where
  initial := M.initial
  register := M.register
  insert s p := (M.update s p).compile s
  query _ _ := .halt false

def toRangeLast (M : Machine Point Point (Option Bool) a w r) : Audit.Last a w r :=
  fun s q => (M.query s q).compile none

/-- Probability of a correct answer by a query that may abort or run forever. -/
def rangeCorrect (e : Audit.Inputs n) (μ : Measure T)
    (F : T → Machine Point Point (Option Bool) a w r) : ℝ≥0∞ :=
  finishing μ F (fun v : (e.X × e.S) × e.J => Audit.stopped e v.1.1 v.1.2)
    (fun v => e.query v.2)
    (fun v b _ => b = some (Audit.parity (Audit.stopped e v.1.1 v.1.2) (e.query v.2)))

/-- Probability of a correct answer after more than u distinct initial reads. -/
def rangeSlow (e : Audit.Inputs n) (μ : Measure T)
    (F : T → Machine Point Point (Option Bool) a w r) (u : ℝ) : ℝ≥0∞ :=
  finishing μ F (fun v : (e.X × e.S) × e.J => Audit.stopped e v.1.1 v.1.2)
    (fun v => e.query v.2)
    (fun v b k => b = some (Audit.parity (Audit.stopped e v.1.1 v.1.2) (e.query v.2)) ∧
      u < (k:ℝ))

/-- Corollary A.2 for arbitrary programs. -/
theorem range_parity_tail (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Audit.Inputs n,
      (∃ p : Params, Recipe ⌈C⌉₊ n p ∧ ∃ fit : 32*(p.L+1)*p.N+1 ≤ n, e = Audit.flatLaw p fit) ∧
      ∀ a w r : ℕ, 1 ≤ w → (a:ℝ) ≤ (Real.log n)^2 → (w:ℝ) ≤ (Real.log n)^2 →
        (r:ℝ) ≤ (Real.log n)^2 →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine Point Point (Option Bool) a w r), TailStatistics F →
        2/3 ≤ rangeCorrect e μ F →
        rangeWork e μ F ≤ ENNReal.ofReal (e.m * (w:ℝ)^C) →
        ENNReal.ofReal (5/96) < rangeSlow e μ F
          (c * (Real.log n / Real.log (Real.log n))^2) := by
  obtain ⟨c,hc,n₀,h⟩ := Audit.flat_third_tail ⌈C⌉₊
  refine ⟨c,hc,n₀,?_⟩
  intro n hn
  obtain ⟨e,he,hb⟩ := h n hn
  refine ⟨e,he,?_⟩
  intro a w r hw ha hw' hr T _ μ _ F hF hs hu
  letI := e.xn
  letI := e.sn
  letI := e.jn
  let u := c * (Real.log n / Real.log (Real.log n))^2
  have hu' : rangeWork e μ F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hl (v : (e.X × e.S) × e.J) : ∃ x, Audit.stopped e v.1.1 v.1.2 <+: e.points x :=
    ⟨v.1.1,List.take_prefix _ _⟩
  obtain ⟨iu,eu⟩ := transfer_work μ hF.toStatistics e.points hu'
  obtain ⟨ia,ea⟩ := transfer_tail μ hF e.points
    (fun v : (e.X × e.S) × e.J => Audit.stopped e v.1.1 v.1.2) (fun v => e.query v.2)
    (fun v b _ => b = some (Audit.parity (Audit.stopped e v.1.1 v.1.2) (e.query v.2)))
    (fun _ _ => by simp) hl hu'
  obtain ⟨it,et⟩ := transfer_tail μ hF e.points
    (fun v : (e.X × e.S) × e.J => Audit.stopped e v.1.1 v.1.2) (fun v => e.query v.2)
    (fun v b k => b = some (Audit.parity (Audit.stopped e v.1.1 v.1.2) (e.query v.2)) ∧
      u < (k:ℝ)) (fun _ _ => by simp) hl hu'
  have eA : (fun z => Audit.lastAccuracy e (toRangeUpdates (F z)) (toRangeLast (F z))) = _ :=
    funext fun z => (Batching.joint_mean (fun v : (e.X × e.S) × e.J =>
      if (treeFinish (F z) (Audit.stopped e v.1.1 v.1.2) (e.query v.2)).1 =
        some (Audit.parity (Audit.stopped e v.1.1 v.1.2) (e.query v.2))
      then (1:ℝ) else 0)).symm
  have eT : (fun z => Audit.slowCorrect e (toRangeUpdates (F z)) (toRangeLast (F z)) u) = _ :=
    funext fun z => (Batching.joint_mean (fun v : (e.X × e.S) × e.J =>
      if (treeFinish (F z) (Audit.stopped e v.1.1 v.1.2) (e.query v.2)).1 =
        some (Audit.parity (Audit.stopped e v.1.1 v.1.2) (e.query v.2)) ∧
        u < ((treeFinish (F z) (Audit.stopped e v.1.1 v.1.2) (e.query v.2)).2:ℝ)
      then (1:ℝ) else 0)).symm
  have hlow := hb a w r ha hw' hr T μ (fun z => toRangeUpdates (F z))
    (fun z => toRangeLast (F z)) (by rw [eT]; exact it) (by rw [eA]; exact ia) iu
    (by rw [eA]; exact (two_thirds hs (finishing_ne_top μ F _ _ _)).trans_eq ea.symm)
    (eu.trans_le ((ENNReal.toReal_le_of_le_ofReal (by positivity) hu).trans
      (mul_le_mul_of_nonneg_left (rpow_ceil C hw) (Nat.cast_nonneg _))))
  rw [eT] at hlow
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (finishing_ne_top μ F _ _ _)).mpr
    (hlow.trans_eq et)

/-! ## Path parity -/

section path
variable (p : Params)

def toPath {B L : ℕ} (M : Machine Deposit (ExposureDigits.Query L B) Bool a w r) :
    ButterflyLB.Machine B L a w r where
  initial := M.initial
  register := M.register
  update s e := (M.update s e).compile s
  query s q := (M.query s q).compile false

def pathWork (μ : Measure T) {R : Type}
    (F : T → Machine Deposit (ExposureDigits.Query p.L p.B) R a w r) : ℝ≥0∞ :=
  expectedWork μ F (ButterflyLB.full p)

def pathQuery (μ : Measure T) {R : Type}
    (F : T → Machine Deposit (ExposureDigits.Query p.L p.B) R a w r) : ℝ≥0∞ :=
  expectedQuery μ F (fun v : (p.Table × p.Mark) × p.Coord => p.deposits v.1.1 v.1.2)
    (fun v => v.2)

def pathAccuracy (μ : Measure T)
    (F : T → Machine Deposit (ExposureDigits.Query p.L p.B) Bool a w r) : ℝ≥0∞ :=
  accuracy μ F (fun v : (p.Table × p.Mark) × p.Coord => p.deposits v.1.1 v.1.2)
    (fun v => v.2) (fun v b => b = ButterflyLB.answer (p.deposits v.1.1 v.1.2) v.2)

end path

/-- Theorem 1.1 for arbitrary programs. -/
theorem path_parity (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ law : ℕ → Params, ∀ A : ℝ, ∀ᶠ n : ℕ in atTop,
      let p := law n
      Recipe ⌈C⌉₊ n p ∧ ButterflyLB.SizeBounds ⌈C⌉₊ n p ∧
      (∀ X t, (ButterflyLB.full p X).length ≤ n ∧
        (∀ e ∈ ButterflyLB.full p X, e.Valid p.B p.L) ∧
        p.deposits X t <+: ButterflyLB.full p X) ∧
      ∀ a w r : ℕ, 1 ≤ w → (a:ℝ) ≤ A*Real.log n → (w:ℝ) ≤ A*Real.log n →
        (r:ℝ) ≤ A*Real.log n →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine Deposit (ExposureDigits.Query p.L p.B) Bool a w r), Statistics F →
        2/3 ≤ pathAccuracy p μ F →
        pathWork p μ F ≤ ENNReal.ofReal (2*(p.N:ℝ)*p.L*(w:ℝ)^C) →
        ENNReal.ofReal (c * (Real.log n / Real.log (Real.log n))^2) ≤ pathQuery p μ F := by
  obtain ⟨c,hc,law,h⟩ := ButterflyLB.path_bounded_error_real C
  refine ⟨c,hc,law,fun A => ?_⟩
  filter_upwards [h A] with n hn
  intro p
  refine ⟨hn.1,hn.2.1,hn.2.2.1,?_⟩
  intro a w r hw ha hw' hr T _ μ _ F hF hs hu
  by_cases hq : pathQuery p μ F = ⊤
  · rw [hq]
    exact le_top
  have hu' : pathWork p μ F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  obtain ⟨⟨iu,eu⟩,⟨iq,eq⟩,⟨ia,ea⟩⟩ := transfer μ hF (ButterflyLB.full p)
    (fun v : (p.Table × p.Mark) × p.Coord => p.deposits v.1.1 v.1.2) (fun v => v.2)
    (fun v b => b = ButterflyLB.answer (p.deposits v.1.1 v.1.2) v.2) false hu' hq
  refine ENNReal.ofReal_le_of_le_toReal ?_
  refine (hn.2.2.2 a w r hw ha hw' hr T μ (fun z => toPath (F z)) iq iu ia ?_ ?_).trans_eq eq
  · exact (two_thirds hs (accuracy_ne_top μ F _ _ _)).trans_eq ea.symm
  · exact eu.trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) hu)

/-! ## Rectangle stabbing -/

def toStabbing (M : Machine StabbingLB.Rectangle Point Bool a w r) :
    StabbingLB.Machine a w r where
  initial := M.initial
  register := M.register
  insert s p := (M.update s p).compile s
  query s q := (M.query s q).compile false

def stabbingWork (e : StabbingLB.Inputs n) (μ : Measure T)
    (F : T → Machine StabbingLB.Rectangle Point Bool a w r) : ℝ≥0∞ :=
  expectedWork μ F e.rectangles

def stabbingQuery (e : StabbingLB.Inputs n) (μ : Measure T)
    (F : T → Machine StabbingLB.Rectangle Point Bool a w r) : ℝ≥0∞ :=
  expectedQuery μ F (fun v : (e.X × e.S) × e.J => StabbingLB.stopped e v.1.1 v.1.2)
    (fun v => e.query v.2)

def stabbingAccuracy (e : StabbingLB.Inputs n) (μ : Measure T)
    (F : T → Machine StabbingLB.Rectangle Point Bool a w r) : ℝ≥0∞ :=
  accuracy μ F (fun v : (e.X × e.S) × e.J => StabbingLB.stopped e v.1.1 v.1.2)
    (fun v => e.query v.2)
    (fun v b => b = StabbingLB.parity (StabbingLB.stopped e v.1.1 v.1.2) (e.query v.2))

/-- Corollary 1.3(i) for arbitrary programs at average error at most 1/3. -/
theorem stabbing (C A : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : StabbingLB.Inputs n,
      ∀ a w r : ℕ, 1 ≤ w → (a:ℝ) ≤ A*Real.log n → (w:ℝ) ≤ A*Real.log n →
        (r:ℝ) ≤ A*Real.log n →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine StabbingLB.Rectangle Point Bool a w r), Statistics F →
        2/3 ≤ stabbingAccuracy e μ F →
        stabbingWork e μ F ≤ ENNReal.ofReal (e.m * (w:ℝ)^C) →
        ENNReal.ofReal (c * (Real.log n / Real.log (Real.log n))^2) ≤
          stabbingQuery e μ F := by
  obtain ⟨c,hc,n₀,h⟩ := StabbingLB.stabbing_bounded_error C A
  refine ⟨c,hc,n₀,?_⟩
  intro n hn
  obtain ⟨e,hb⟩ := h n hn
  refine ⟨e,?_⟩
  intro a w r hw ha hw' hr T _ μ _ F hF hs hu
  by_cases hq : stabbingQuery e μ F = ⊤
  · rw [hq]
    exact le_top
  letI := e.xn
  letI := e.sn
  letI := e.jn
  have hu' : stabbingWork e μ F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  obtain ⟨⟨iu,eu⟩,⟨iq,eq⟩,⟨ia,ea⟩⟩ := transfer μ hF e.rectangles
    (fun v : (e.X × e.S) × e.J => StabbingLB.stopped e v.1.1 v.1.2) (fun v => e.query v.2)
    (fun v b => b = StabbingLB.parity (StabbingLB.stopped e v.1.1 v.1.2) (e.query v.2))
    false hu' hq
  refine ENNReal.ofReal_le_of_le_toReal ?_
  refine (hb a w r hw ha hw' hr T μ (fun z => toStabbing (F z)) iq iu ia ?_ ?_).trans_eq eq
  · exact (two_thirds hs (accuracy_ne_top μ F _ _ _)).trans_eq ea.symm
  · exact eu.trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) hu)

/-- Error at most 1/3, amortized update cost at most w^C and expected query cost
at most tq on every list of at most n distinct rectangles and every point. -/
def StabbingGuarantee (n : ℕ) (C : ℝ) (tq : ℝ≥0∞) (μ : Measure T)
    (F : T → Machine StabbingLB.Rectangle Point Bool a w r) : Prop :=
  ∀ l : List StabbingLB.Rectangle, l.length ≤ n → l.Nodup →
    (∀ R ∈ l, StabbingLB.valid n R) →
    (∫⁻ z, work (F z) l ∂μ) ≤ ENNReal.ofReal (l.length * (w:ℝ)^C) ∧
    ∀ q, Audit.inside n q →
      (∫⁻ z, queryWork (F z) l q ∂μ) ≤ tq ∧
      2/3 ≤ μ {z | Answers (F z) l q fun b => b = StabbingLB.parity l q}

/-- Corollary 1.3(i) with error at most 1/3 on every input. -/
theorem stabbing_every_input (C A : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a w r : ℕ, 1 ≤ w →
      (a:ℝ) ≤ A*Real.log n → (w:ℝ) ≤ A*Real.log n → (r:ℝ) ≤ A*Real.log n →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine StabbingLB.Rectangle Point Bool a w r) (tq : ℝ≥0∞), Statistics F →
        StabbingGuarantee n C tq μ F →
        ENNReal.ofReal (c * (Real.log n / Real.log (Real.log n))^2) ≤ tq := by
  obtain ⟨c,hc,n₀,h⟩ := stabbing C A
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  obtain ⟨e,hb⟩ := h n hn
  intro a w r hw ha hw' hr T _ μ _ F tq hF g
  letI := e.xn
  letI := e.sn
  letI := e.jn
  have hm : e.m ≤ n := (Nat.le_succ _).trans e.fits
  have hs (v : (e.X × e.S) × e.J) := (g (StabbingLB.stopped e v.1.1 v.1.2)
    (((List.take_prefix _ _).length_le.trans_eq (e.length v.1.1)).trans hm)
    ((e.legal v.1.1).1.sublist (List.take_prefix _ _).sublist)
    (fun R hR => (e.legal v.1.1).2 R ((List.take_prefix _ _).subset hR))).2 _ (e.grid v.2)
  refine (hb a w r hw ha hw' hr T μ F hF (le_avg fun v => (hs v).2) ?_).trans
    (avg_le fun v => (hs v).1)
  refine avg_le fun x => ?_
  have := (g (e.rectangles x) ((e.length x).trans_le hm) (e.legal x).1 (e.legal x).2).1
  rwa [e.length] at this

/-! ## Prefix selection and range median -/

/-- The queries of the array problems, with endpoints i and j and rank k. -/
abbrev RankQuery := ℕ × ℕ × ℕ

def toSelection (M : Machine Point RankQuery Bool a w r) : SelectionLB.Machine a w r where
  initial := M.initial
  register := M.register
  write s i v := (M.update s (i,v)).compile s
  query s i j k := (M.query s (i,j,k)).compile false

def toIndex (M : Machine Point RankQuery ℕ a w r) : SelectionLB.IndexMachine a w r where
  initial := M.initial
  register := M.register
  write s i v := (M.update s (i,v)).compile s
  query s i j k := (M.query s (i,j,k)).compile 0

/-- Amortized update cost at most w^C, expected query cost at most tq and error
at most 1/3 on every legal history from the zero array and every valid query.
The set ok holds the correct answers for a given array and query. -/
def SelectionGuarantee {R : Type} (ok : (ℕ → ℕ) → ℕ → ℕ → ℕ → R → Prop) (n : ℕ) (med : Bool)
    (C : ℝ) (tq : ℝ≥0∞) (μ : Measure T) (F : T → Machine Point RankQuery R a w r) : Prop :=
  ∀ l : List Point, SelectionLB.Legal n l →
    (∫⁻ z, work (F z) l ∂μ) ≤ ENNReal.ofReal (l.length * (w:ℝ)^C) ∧
    ∀ i j k, SelectionLB.Valid n med i j k →
      (∫⁻ z, queryWork (F z) l (i,j,k) ∂μ) ≤ tq ∧
      2/3 ≤ μ {z | Answers (F z) l (i,j,k) (ok (SelectionLB.applyWrites l) i j k)}

/-- The answer is the parity of an index that holds the requested rank. -/
def ParityOK (S : ℕ → ℕ) (i j k : ℕ) (b : Bool) : Prop :=
  ∃ t, SelectionLB.IsRank S i j k t ∧ b = decide (t%2 = 1)

/-- The expected query cost is quadratic for every such data structure. With
med = false all queries are prefixes. With med = true they ask for the lower
median. -/
def SelectionBound {R : Type} (ok : (ℕ → ℕ) → ℕ → ℕ → ℕ → R → Prop) (med : Bool)
    (C A : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ a w r : ℕ, 2 ≤ w →
    (a:ℝ) ≤ A*Real.log n → (w:ℝ) ≤ A*Real.log n → (r:ℝ) ≤ A*Real.log n →
    ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
      (F : T → Machine Point RankQuery R a w r) (tq : ℝ≥0∞), Statistics F →
      SelectionGuarantee ok n med C tq μ F →
        ENNReal.ofReal (c * (Real.log n / Real.log (Real.log n))^2) ≤ tq

private theorem real_two_thirds {μ : Measure T} [IsProbabilityMeasure μ] {S : Set T}
    (h : 2/3 ≤ μ S) : (2:ℝ)/3 ≤ μ.real S := two_thirds h (measure_ne_top _ _)

theorem parity_guarantee {med : Bool} {C : ℝ} {tq : ℝ≥0∞} (htq : tq ≠ ⊤) (μ : Measure T)
    [IsProbabilityMeasure μ] {F : T → Machine Point RankQuery Bool a w r} (hF : Statistics F)
    (g : SelectionGuarantee ParityOK n med C tq μ F) :
    SelectionLB.BoundedGuarantee n med C tq.toReal μ (fun z => toSelection (F z)) := by
  intro l hl
  obtain ⟨hu,h⟩ := g l hl
  obtain ⟨iu,eu⟩ := hF.tree_work μ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu)
  refine ⟨iu,eu.trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) hu),?_⟩
  intro i j k hk
  obtain ⟨hq,hs⟩ := h i j k hk
  have hq' := ne_top_of_le_ne_top htq hq
  obtain ⟨iq,eq⟩ := hF.tree_query μ false hq'
  obtain ⟨hm,he⟩ := hF.tree_answers μ false hq' (ParityOK (SelectionLB.applyWrites l) i j k)
  exact ⟨iq,eq.trans_le (ENNReal.toReal_mono htq hq),hm,(real_two_thirds hs).trans_eq he.symm⟩

theorem index_guarantee {med : Bool} {C : ℝ} {tq : ℝ≥0∞} (htq : tq ≠ ⊤) (μ : Measure T)
    [IsProbabilityMeasure μ] {F : T → Machine Point RankQuery ℕ a w r} (hF : Statistics F)
    (g : SelectionGuarantee SelectionLB.IsRank n med C tq μ F) :
    SelectionLB.BoundedIndexGuarantee n med C tq.toReal μ (fun z => toIndex (F z)) := by
  intro l hl
  obtain ⟨hu,h⟩ := g l hl
  obtain ⟨iu,eu⟩ := hF.tree_work μ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu)
  refine ⟨iu,eu.trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) hu),?_⟩
  intro i j k hk
  obtain ⟨hq,hs⟩ := h i j k hk
  have hq' := ne_top_of_le_ne_top htq hq
  obtain ⟨iq,eq⟩ := hF.tree_query μ 0 hq'
  obtain ⟨_,he⟩ := hF.tree_answers μ 0 hq' (SelectionLB.IsRank (SelectionLB.applyWrites l) i j k)
  exact ⟨iq,eq.trans_le (ENNReal.toReal_mono htq hq),
    fun v => (hF.tree_answers μ 0 hq' (· = v)).1,(real_two_thirds hs).trans_eq he.symm⟩

theorem selection_parity (med : Bool) (C A : ℝ) (hc : 1 ≤ C) (hA : 0 ≤ A) :
    SelectionBound ParityOK med C A := by
  obtain ⟨c,hc',h⟩ := SelectionLB.order_statistics_bounded_error med C A hc hA
  refine ⟨c,hc',?_⟩
  filter_upwards [h] with n hn
  intro a w r hw ha hw' hr T _ μ _ F tq hF g
  by_cases htq : tq = ⊤
  · rw [htq]
    exact le_top
  exact ENNReal.ofReal_le_of_le_toReal
    (hn a w r hw ha hw' hr T μ _ _ (parity_guarantee htq μ hF g))

theorem selection_index (med : Bool) (C A : ℝ) (hc : 1 ≤ C) (hA : 0 ≤ A) :
    SelectionBound SelectionLB.IsRank med C A := by
  obtain ⟨c,hc',h⟩ := SelectionLB.index_bounded_error med C A hc hA
  refine ⟨c,hc',?_⟩
  filter_upwards [h] with n hn
  intro a w r hw ha hw' hr T _ μ _ F tq hF g
  by_cases htq : tq = ⊤
  · rw [htq]
    exact le_top
  exact ENNReal.ofReal_le_of_le_toReal
    (hn a w r hw ha hw' hr T μ _ _ (index_guarantee htq μ hF g))

/-- Corollary 1.3(ii) for arbitrary programs with error at most 1/3, for the
parity of the index and for the index itself. -/
theorem prefix_selection (C A : ℝ) (hc : 1 ≤ C) (hA : 0 ≤ A) :
    SelectionBound ParityOK false C A ∧ SelectionBound SelectionLB.IsRank false C A :=
  ⟨selection_parity false C A hc hA,selection_index false C A hc hA⟩

/-- Corollary 1.3(iii) for arbitrary programs with error at most 1/3, for the
parity of the index and for the index itself. -/
theorem range_median (C A : ℝ) (hc : 1 ≤ C) (hA : 0 ≤ A) :
    SelectionBound ParityOK true C A ∧ SelectionBound SelectionLB.IsRank true C A :=
  ⟨selection_parity true C A hc hA,selection_index true C A hc hA⟩

end
end CellProbe

#print axioms CellProbe.range_parity
#print axioms CellProbe.range_parity_every_input
#print axioms CellProbe.range_parity_tail
#print axioms CellProbe.path_parity
#print axioms CellProbe.stabbing
#print axioms CellProbe.stabbing_every_input
#print axioms CellProbe.prefix_selection
#print axioms CellProbe.range_median
