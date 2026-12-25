import ProgramBounds
import StatementChecks
import BoundedErrorChecks

/-!
# Checks and consequences of the program model

* `CellProbe.path_parity_tail` and `CellProbe.range_parity_reads`: Theorem 3.1
  and the last sentence of Corollary A.2 for arbitrary programs.
* `CellProbe.Process.program_run`: an algorithm with any set of internal states,
  finite or not, is a `Program` with the same runs.
* `CellProbe.ofTree_run`: every finite tree is a `Program` with the same runs.
  So the bounds for programs contain those for trees.
* `CellProbe.range_parity_met`, `CellProbe.stabbing_met` and `CellProbe.selection_met`: the hypotheses of the
  bounds in `ProgramBounds.lean` can be met.
-/

namespace CellProbe
open RangeParity RangeParity.Replay RangeParity.Online MeasureTheory
open RangeParity.Geometry (Deposit)
open Audit (Word Mem Point Snapshot eval)
open scoped ENNReal
open _root_.Filter
noncomputable section
set_option maxHeartbeats 1200000

variable {a w r n : ℕ} {R U Q T : Type} [MeasurableSpace T]

/-! ## Theorem 3.1 -/

section path
variable (p : Params)

def toPathUpdates {B L : ℕ} (M : Machine Deposit (ExposureDigits.Query L B) (Option Bool) a w r) :
    ButterflyLB.Machine B L a w r where
  initial := M.initial
  register := M.register
  update s e := (M.update s e).compile s
  query _ _ := .halt false

def toPathLast {B L : ℕ} (M : Machine Deposit (ExposureDigits.Query L B) (Option Bool) a w r) :
    ButterflyLB.Last B L a w r := fun s q => (M.query s q).compile none

/-- Probability of a correct answer by a query that may abort or run forever. -/
def pathCorrect (μ : Measure T)
    (F : T → Machine Deposit (ExposureDigits.Query p.L p.B) (Option Bool) a w r) : ℝ≥0∞ :=
  finishing μ F (fun v : (p.Table × p.Mark) × p.Coord => p.deposits v.1.1 v.1.2) (fun v => v.2)
    (fun v b _ => b = some (ButterflyLB.answer (p.deposits v.1.1 v.1.2) v.2))

/-- Probability of a correct answer after more than u distinct initial reads. -/
def pathSlow (μ : Measure T)
    (F : T → Machine Deposit (ExposureDigits.Query p.L p.B) (Option Bool) a w r)
    (u : ℝ) : ℝ≥0∞ :=
  finishing μ F (fun v : (p.Table × p.Mark) × p.Coord => p.deposits v.1.1 v.1.2) (fun v => v.2)
    (fun v b k => b = some (ButterflyLB.answer (p.deposits v.1.1 v.1.2) v.2) ∧ u < (k:ℝ))

end path

/-- Theorem 3.1 for arbitrary programs. -/
theorem path_parity_tail (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ law : ℕ → Params, ∀ᶠ n : ℕ in atTop,
      let p := law n
      Recipe ⌈C⌉₊ n p ∧ ButterflyLB.SizeBounds ⌈C⌉₊ n p ∧
      ∀ a w r : ℕ, 1 ≤ w → (a:ℝ) ≤ (Real.log n)^2 → (w:ℝ) ≤ (Real.log n)^2 →
        (r:ℝ) ≤ (Real.log n)^2 →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine Deposit (ExposureDigits.Query p.L p.B) (Option Bool) a w r),
        TailStatistics F →
        2/3 ≤ pathCorrect p μ F →
        pathWork p μ F ≤ ENNReal.ofReal (8*(p.N:ℝ)*p.L*(w:ℝ)^C) →
        ENNReal.ofReal (5/96) < pathSlow p μ F
          (c * (Real.log n / Real.log (Real.log n))^2) := by
  obtain ⟨c,hc,law,h⟩ := ButterflyLB.path_third_tail ⌈C⌉₊
  refine ⟨c,hc,law,?_⟩
  filter_upwards [h] with n hn
  intro p
  refine ⟨hn.1,hn.2.1,?_⟩
  intro a w r hw ha hw' hr T _ μ _ F hF hs hu
  let u := c * (Real.log n / Real.log (Real.log n))^2
  have hu' : pathWork p μ F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hl (v : (p.Table × p.Mark) × p.Coord) :
      ∃ X, p.deposits v.1.1 v.1.2 <+: ButterflyLB.full p X :=
    ⟨v.1.1,(ButterflyLB.legal_updates p v.1.1 v.1.2).2.2.2⟩
  have hf (ok : (p.Table × p.Mark) × p.Coord → Option Bool → ℕ → Prop) :
      finishing μ F (fun v => p.deposits v.1.1 v.1.2) (fun v => v.2) ok ≠ ⊤ :=
    ((avg_le fun _ => prob_le_one).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨iu,eu⟩ := transfer_work μ hF.toStatistics (ButterflyLB.full p) hu'
  obtain ⟨ia,ea⟩ := transfer_tail μ hF (ButterflyLB.full p)
    (fun v : (p.Table × p.Mark) × p.Coord => p.deposits v.1.1 v.1.2) (fun v => v.2)
    (fun v b _ => b = some (ButterflyLB.answer (p.deposits v.1.1 v.1.2) v.2))
    (fun _ _ => by simp) hl hu'
  obtain ⟨it,et⟩ := transfer_tail μ hF (ButterflyLB.full p)
    (fun v : (p.Table × p.Mark) × p.Coord => p.deposits v.1.1 v.1.2) (fun v => v.2)
    (fun v b k => b = some (ButterflyLB.answer (p.deposits v.1.1 v.1.2) v.2) ∧ u < (k:ℝ))
    (fun _ _ => by simp) hl hu'
  have eA : (fun z => ButterflyLB.lastAccuracy p (toPathUpdates (F z)) (toPathLast (F z))) = _ :=
    funext fun z => (Batching.joint_mean (fun v : (p.Table × p.Mark) × p.Coord =>
      if (treeFinish (F z) (p.deposits v.1.1 v.1.2) v.2).1 =
        some (ButterflyLB.answer (p.deposits v.1.1 v.1.2) v.2) then (1:ℝ) else 0)).symm
  have eT : (fun z => ButterflyLB.slowCorrect p (toPathUpdates (F z)) (toPathLast (F z)) u) = _ :=
    funext fun z => (Batching.joint_mean (fun v : (p.Table × p.Mark) × p.Coord =>
      if (treeFinish (F z) (p.deposits v.1.1 v.1.2) v.2).1 =
        some (ButterflyLB.answer (p.deposits v.1.1 v.1.2) v.2) ∧
        u < ((treeFinish (F z) (p.deposits v.1.1 v.1.2) v.2).2:ℝ)
      then (1:ℝ) else 0)).symm
  have hs' : (2:ℝ)/3 ≤ (pathCorrect p μ F).toReal := by
    simpa using ENNReal.toReal_mono (hf _) hs
  have hpow : (w:ℝ)^C ≤ (w:ℝ)^⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hw) (Nat.le_ceil C)
  have hlow := hn.2.2.2 a w r ha hw' hr T μ (fun z => toPathUpdates (F z))
    (fun z => toPathLast (F z)) (by rw [eT]; exact it) (by rw [eA]; exact ia) iu
    (by rw [eA]; exact hs'.trans_eq ea.symm)
    (eu.trans_le ((ENNReal.toReal_le_of_le_ofReal (by positivity) hu).trans
      (mul_le_mul_of_nonneg_left hpow (by positivity))))
  rw [eT] at hlow
  exact (ENNReal.ofReal_lt_iff_lt_toReal (by norm_num) (hf _)).mpr (hlow.trans_eq et)

/-! ## Expected initial reads of an abortable query -/

/-- Expected number of distinct initial reads. A run that does not halt is
counted as zero, so a lower bound also holds if its reads are included. -/
def rangeReads (e : Audit.Inputs n) (μ : Measure T)
    (F : T → Machine Point Point (Option Bool) a w r) : ℝ≥0∞ :=
  avg fun v : (e.X × e.S) × e.J => ∫⁻ z,
    (ask (F z) (Audit.stopped e v.1.1 v.1.2) (e.query v.2)).elim 0
      (fun t => (firstReads t.2 ∅ : ℝ≥0∞)) ∂μ

/-- Corollary A.2, last sentence, for arbitrary programs. -/
theorem range_parity_reads (C : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ e : Audit.Inputs n,
      ∀ a w r : ℕ, 1 ≤ w → (a:ℝ) ≤ (Real.log n)^2 → (w:ℝ) ≤ (Real.log n)^2 →
        (r:ℝ) ≤ (Real.log n)^2 →
      ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
        (F : T → Machine Point Point (Option Bool) a w r), TailStatistics F →
        2/3 ≤ rangeCorrect e μ F →
        rangeWork e μ F ≤ ENNReal.ofReal (e.m * (w:ℝ)^C) →
        ENNReal.ofReal (c * (Real.log n / Real.log (Real.log n))^2) ≤ rangeReads e μ F := by
  obtain ⟨c,hc,n₀,h⟩ := range_parity_tail C
  refine ⟨c*(5/96),by positivity,n₀,?_⟩
  intro n hn
  obtain ⟨e,_,hb⟩ := h n hn
  refine ⟨e,?_⟩
  intro a w r hw ha hw' hr T _ μ _ F hF hs hu
  let u := c * (Real.log n / Real.log (Real.log n))^2
  have hu0 : 0 ≤ u := by positivity
  have ht := (hb a w r hw ha hw' hr T μ F hF hs hu).le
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

/-! ## Algorithms with internal states -/

/-- An algorithm with internal states S. Each state fixes the next action, and
the word read or written leads to the next state. There is no restriction on
S or on the two functions. -/
structure Process (a w : ℕ) (R S : Type) where
  start : S
  next : S → Action a w R
  reply : S → Word w → S

namespace Process
variable {S : Type} (A : Process a w R S)

/-- A run within the given number of steps, from an internal state. -/
def runFrom : ℕ → S → Mem a w → Option (Result a w R)
  | 0, _, _ => none
  | n+1, s, m =>
    match A.next s with
    | .halt v => some (m,v,[])
    | .read i => (runFrom n (A.reply s (m i)) m).map (push (true,i))
    | .write i v =>
      (runFrom n (A.reply s v) (fun j => if j = i then v else m j)).map (push (false,i))

/-- The state is a function of the words probed so far. -/
def state (h : List (Word w)) : S := h.foldr (fun v s => A.reply s v) A.start

def program : Program a w R := fun h => A.next (A.state h)

theorem program_run (n : ℕ) (h : List (Word w)) (m : Mem a w) :
    A.program.runFor n h m = A.runFrom n (A.state h) m := by
  induction n generalizing h m with
  | zero => rfl
  | succ n ih =>
    rw [Program.runFor,runFrom]
    change (match A.next (A.state h) with
      | .halt v => _
      | .read i => _
      | .write i v => _) = _
    cases A.next (A.state h) with
    | halt v => rfl
    | read i => simp only [ih]; rfl
    | write i v => simp only [ih]; rfl

end Process

/-! ## Finite trees are programs -/

/-- The action of a tree after the given replies, the earliest first. -/
def follow : Tree (Word a) (Word w) R → List (Word w) → Action a w R
  | .halt v, _ => .halt v
  | .read i _, [] => .read i
  | .read _ k, v :: h => follow (k v) h
  | .write i v _, [] => .write i v
  | .write _ _ t, _ :: h => follow t h

def ofTree (t : Tree (Word a) (Word w) R) : Program a w R := fun h => follow t h.reverse

private theorem follow_run (P : Program a w R) (t : Tree (Word a) (Word w) R)
    (h : List (Word w)) (hP : ∀ g : List (Word w), P (g.reverse ++ h) = follow t g) (m : Mem a w) :
    ∃ n s, P.runFor n h m = some s ∧ (s.1,s.2.1,s.2.2.length) = eval t m := by
  induction t generalizing h m with
  | halt v =>
    have h0 := hP []
    simp only [List.reverse_nil,List.nil_append,follow] at h0
    exact ⟨1,(m,v,[]),by simp [Program.runFor,h0],rfl⟩
  | read i k ih =>
    have h0 := hP []
    simp only [List.reverse_nil,List.nil_append,follow] at h0
    obtain ⟨n,s,hs,he⟩ := ih (m i) (m i :: h)
      (fun g => by simpa [follow] using hP (m i :: g)) m
    refine ⟨n+1,push (true,i) s,by simp [Program.runFor,h0,hs],?_⟩
    simp only [eval,← he,push,List.length_cons]
  | write i v t ih =>
    have h0 := hP []
    simp only [List.reverse_nil,List.nil_append,follow] at h0
    obtain ⟨n,s,hs,he⟩ := ih (v :: h)
      (fun g => by simpa [follow] using hP (v :: g)) (fun j => if j = i then v else m j)
    refine ⟨n+1,push (false,i) s,by simp [Program.runFor,h0,hs],?_⟩
    simp only [eval,← he,push,List.length_cons]

theorem ofTree_run (t : Tree (Word a) (Word w) R) (m : Mem a w) :
    ∃ s, (ofTree t).run m = some s ∧ (s.1,s.2.1,s.2.2.length) = eval t m := by
  obtain ⟨n,s,hs,he⟩ := follow_run (ofTree t) t [] (fun g => by simp [ofTree]) m
  exact ⟨s,((ofTree t).run_eq_some m s).mpr ⟨n,hs⟩,he⟩

/-- A data structure given by finite trees. -/
def ofTrees (m : Mem a w) (z : Word r) (upd : Word r → U → Tree (Word a) (Word w) (Word r))
    (qry : Word r → Q → Tree (Word a) (Word w) R) : Machine U Q R a w r :=
  ⟨m,z,fun s u => ofTree (upd s u),fun s q => ofTree (qry s q)⟩

/-- The programs and the trees run alike on every input. -/
theorem ofTrees_exec (m : Mem a w) (z : Word r)
    (upd : Word r → U → Tree (Word a) (Word w) (Word r))
    (qry : Word r → Q → Tree (Word a) (Word w) R) (l : List U) :
    exec (ofTrees m z upd qry) l = some (l.foldl (fun s u =>
      let t := eval (upd s.2.1 u) s.1
      (t.1,t.2.1,s.2.2 + t.2.2)) (m,z,0)) := by
  unfold exec
  change l.foldl _ (some (m,z,0)) = _
  generalize ((m,z,0) : Snapshot a w r) = s₀
  induction l generalizing s₀ with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨s,hs,he⟩ := ofTree_run (upd s₀.2.1 u) s₀.1
    rw [List.foldl_cons,List.foldl_cons,← ih]
    congr 1
    change ((ofTree (upd s₀.2.1 u)).run s₀.1).map _ = _
    rw [hs,← he]
    rfl

theorem ofTrees_ask (m : Mem a w) (z : Word r)
    (upd : Word r → U → Tree (Word a) (Word w) (Word r))
    (qry : Word r → Q → Tree (Word a) (Word w) R) (l : List U) (q : Q) :
    ∃ t, ask (ofTrees m z upd qry) l q = some t ∧ (t.1,t.2.length) =
      (let s := l.foldl (fun s u =>
        let t := eval (upd s.2.1 u) s.1
        (t.1,t.2.1,s.2.2 + t.2.2)) (m,z,0)
      (eval (qry s.2.1 q) s.1).2) := by
  unfold ask
  rw [ofTrees_exec,Option.bind_some]
  obtain ⟨s,hs,he⟩ := ofTree_run (qry _ q) (l.foldl (fun s u =>
    let t := eval (upd s.2.1 u) s.1
    (t.1,t.2.1,s.2.2 + t.2.2)) (m,z,0)).1
  refine ⟨s.2,?_,congrArg Prod.snd he⟩
  change ((ofTree _).run _).map _ = _
  rw [hs]
  rfl

/-- A data structure without randomness satisfies `Randomized`. -/
theorem randomized_const (M : Machine U Q R a w r) : Randomized fun _ : T => M :=
  ⟨Observable.const _,Observable.const _,fun _ _ _ => Observable.const _,
    fun _ _ _ => Observable.const _⟩

/-! ## The hypotheses can be met -/

private theorem one_le_budget {C : ℝ} (hC : 1 ≤ C) (hw : 1 ≤ w) (k : ℕ) :
    (k : ℝ≥0∞) ≤ ENNReal.ofReal (k * (w:ℝ)^C) := by
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hw) (by linarith)))

private theorem sure {M : Machine U Q R a w r} {l : List U} {q : Q} {ok : R → Prop}
    (h : Answers M l q ok) :
    (2/3 : ℝ≥0∞) ≤ (Measure.dirac ()) {_z : Unit | Answers M l q ok} := by
  have : {_z : Unit | Answers M l q ok} = Set.univ := Set.eq_univ_of_forall fun _ => h
  rw [this,measure_univ]
  exact ENNReal.div_le_of_le_mul (by norm_num)

/-- For large n, one program meets all hypotheses of `range_parity` under every
law. Its expected query cost is finite. -/
theorem range_parity_met (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ e : Audit.Inputs n, ∃ (w : ℕ) (M : Machine Point Point Bool w w 0),
      1 ≤ w ∧ (w:ℝ) ≤ (Real.log n)^2 ∧ Randomized (fun _ : Unit => M) ∧
      2/3 ≤ rangeAccuracy e (Measure.dirac ()) (fun _ => M) ∧
      rangeWork e (Measure.dirac ()) (fun _ => M) ≤ ENNReal.ofReal (e.m * (w:ℝ)^C) ∧
      rangeQuery e (Measure.dirac ()) (fun _ => M) ≠ ⊤ := by
  filter_upwards [Audit.nonvacuous] with n hn e
  obtain ⟨w,hw,hw',_,M,hM⟩ := hn
  letI := e.xn
  letI := e.sn
  letI := e.jn
  let P : Machine Point Point Bool w w 0 := ofTrees M.initial M.register M.insert M.query
  have hq (v : (e.X × e.S) × e.J) := (hM (Audit.stopped e v.1.1 v.1.2)
    ((e.legal v.1.1).1.sublist (List.take_sublist _ _))
    (fun p hp => (e.legal v.1.1).2 p (List.mem_of_mem_take hp))).2 (e.query v.2)
  have ht (v : (e.X × e.S) × e.J) := ofTrees_ask M.initial M.register M.insert M.query
    (Audit.stopped e v.1.1 v.1.2) (e.query v.2)
  refine ⟨w,P,hw,hw',randomized_const P,le_avg fun v => sure ?_,avg_le fun x => ?_,?_⟩
  · obtain ⟨t,ht,he⟩ := ht v
    exact ⟨t,ht,congrArg Prod.fst (he.trans (hq v))⟩
  · have hc := (hM (e.points x) (e.legal x).1 (e.legal x).2).1
    rw [lintegral_dirac,work]
    have hx : exec P (e.points x) = some (Audit.run M (e.points x)) :=
      ofTrees_exec M.initial M.register M.insert M.query _
    rw [hx]
    change ((Audit.cost M (e.points x) : ℕ) : ℝ≥0∞) ≤ _
    rw [hc,e.length]
    exact one_le_budget hC hw _
  · refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top (2^w)) (avg_le fun v => ?_)
    obtain ⟨t,ht,he⟩ := ht v
    rw [lintegral_dirac,queryWork,ht]
    exact (congrArg (fun k : ℕ => (k : ℝ≥0∞)) (congrArg Prod.snd (he.trans (hq v)))).le

/-- For large n, one program meets the guarantee for stabbing on every input. -/
theorem stabbing_met (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ (w : ℕ) (M : Machine StabbingLB.Rectangle Point Bool w w 0),
      1 ≤ w ∧ (w:ℝ) ≤ 9*Real.log n ∧ Randomized (fun _ : Unit => M) ∧
      StabbingGuarantee n C (2^w) (Measure.dirac ()) (fun _ => M) := by
  filter_upwards [ModelChecks.width_eventually 4 (by norm_num)] with n hb
  obtain ⟨_,b,h2,hb,ha⟩ := hb
  have hw : 1 ≤ b := by omega
  let D := StabbingLB.direct n hw b 0
  let P : Machine StabbingLB.Rectangle Point Bool b b 0 :=
    ofTrees D.initial D.register D.insert D.query
  refine ⟨b,P,hw,by norm_num at hb; exact hb,randomized_const P,?_⟩
  intro l _ hd hl
  constructor
  · have hx : exec P l = some (StabbingLB.run D l) :=
      ofTrees_exec D.initial D.register D.insert D.query l
    rw [lintegral_dirac,work,hx]
    change (((StabbingLB.run D l).2.2 : ℕ) : ℝ≥0∞) ≤ _
    rw [(StabbingLB.direct_run hw ha l hl).1]
    exact one_le_budget hC hw _
  · intro q _
    obtain ⟨t,ht,he⟩ := ofTrees_ask D.initial D.register D.insert D.query l q
    have hc := he.trans (StabbingLB.direct_correct (r := 0) hw ha l hd hl q)
    refine ⟨?_,sure ⟨t,ht,congrArg Prod.fst hc⟩⟩
    rw [lintegral_dirac,queryWork,ht]
    change ((t.2.length : ℕ) : ℝ≥0∞) ≤ _
    rw [show t.2.length = 2^b from congrArg Prod.snd hc]
    norm_cast

/-- For large n, one program meets the guarantee for prefix selection or range
median, with the full index as its answer. -/
theorem selection_met (med : Bool) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∃ (a w r : ℕ) (M : Machine Point RankQuery ℕ a w r),
      2 ≤ w ∧ (a:ℝ) ≤ 5*Real.log n ∧ (w:ℝ) ≤ 5*Real.log n ∧ (r:ℝ) ≤ 5*Real.log n ∧
      Randomized (fun _ : Unit => M) ∧
      SelectionGuarantee SelectionLB.IsRank n med C n (Measure.dirac ()) (fun _ => M) := by
  filter_upwards [SelectionLB.guarantees_met med C hC] with n hn
  obtain ⟨a,w,r,M,h2,ha,hw,hr,g,_⟩ := hn
  let P : Machine Point RankQuery ℕ a w r :=
    ofTrees M.initial M.register (fun s p => M.write s p.1 p.2)
      (fun s q => M.query s q.1 q.2.1 q.2.2)
  refine ⟨a,w,r,P,h2,ha,hw,hr,randomized_const P,?_⟩
  intro l hl
  obtain ⟨_,hu,h⟩ := g l hl
  constructor
  · have hx : exec P l = some (SelectionLB.run (SelectionLB.toParity M) l) :=
      ofTrees_exec M.initial M.register (fun s p => M.write s p.1 p.2) _ l
    rw [integral_dirac] at hu
    rw [lintegral_dirac,work,hx]
    change (((SelectionLB.run (SelectionLB.toParity M) l).2.2 : ℕ) : ℝ≥0∞) ≤ _
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hu
  · intro i j k hk
    obtain ⟨_,hq,he⟩ := h i j k hk
    obtain ⟨t,ht,hv⟩ := ofTrees_ask M.initial M.register
      (fun s (p : Point) => M.write s p.1 p.2)
      (fun s (q : RankQuery) => M.query s q.1 q.2.1 q.2.2) l (i,j,k)
    have hv' : (t.1,t.2.length) = SelectionLB.indexAsk M l i j k := hv
    rw [ae_dirac_eq] at he
    rw [integral_dirac] at hq
    refine ⟨?_,sure ⟨t,ht,?_⟩⟩
    · rw [lintegral_dirac,queryWork,ht]
      change ((t.2.length : ℕ) : ℝ≥0∞) ≤ _
      rw [show t.2.length = _ from congrArg Prod.snd hv']
      exact_mod_cast hq
    · rw [show t.1 = _ from (Prod.ext_iff.mp hv').1]
      exact he

end
end CellProbe

#print axioms CellProbe.path_parity_tail
#print axioms CellProbe.range_parity_reads
#print axioms CellProbe.Process.program_run
#print axioms CellProbe.ofTree_run
#print axioms CellProbe.range_parity_met
#print axioms CellProbe.stabbing_met
#print axioms CellProbe.selection_met
