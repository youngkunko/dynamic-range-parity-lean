import SignedCorollaries

/-!
# From arbitrary programs to finite decision trees

The lower bounds in this project are proved for finite adaptive read and write
trees. This file proves the step from arbitrary programs to such trees, which
Section 2.2 of the paper argues informally.

A program fixes its next action after every finite sequence of replies. There
is no bound on the number of probes, so a run need not end, and local
computation is free. A run that never halts has no result and infinite cost.

* `Program.compile` cuts a program off after the longest of its finite runs.
  Memory has finitely many states, so this maximum exists, and it does not
  depend on the memory. `Program.compile_run` shows that the finite tree has
  the same final memory, result and cost on every halting run.
  `Program.compile_reads` also preserves the number of distinct initial reads
  for abortable queries.
* `Statistics` requires measurable costs and answer events on fixed inputs.
  `TailStatistics` also covers events involving the initial-read count.
  Neither requires measurability of addresses. `transfer`
  derives that the statistics of the trees are integrable.
* `Randomized.statistics` derives that assumption for every data structure
  whose single steps are random variables.
-/

namespace CellProbe
open RangeParity.Replay MeasureTheory
open Audit (Word Mem Snapshot eval countReads)
open scoped ENNReal Classical
noncomputable section

variable {a w r : ℕ} {R U Q T : Type}

/-! ## Programs -/

/-- The next step of an operation. -/
inductive Action (a w : ℕ) (R : Type) where
  | halt (answer : R)
  | read (addr : Word a)
  | write (addr : Word a) (word : Word w)

/-- An arbitrary deterministic operation. The argument lists the words probed
so far, the latest first. A read adds the word that it finds and a write adds
the word that it stores. -/
abbrev Program (a w : ℕ) (R : Type) := List (Word w) → Action a w R

/-- The probes of a run in order. The bit is true for a read. -/
abbrev Trace (a : ℕ) := List (Bool × Word a)

/-- Final memory, answer and probes of a run that halts. -/
abbrev Result (a w : ℕ) (R : Type) := Mem a w × R × Trace a

def push (p : Bool × Word a) (s : Result a w R) : Result a w R := (s.1,s.2.1,p :: s.2.2)

namespace Program

/-- The run after the replies `h`, if it halts within the given number of steps. -/
def runFor (P : Program a w R) : ℕ → List (Word w) → Mem a w → Option (Result a w R)
  | 0, _, _ => none
  | n+1, h, m =>
    match P h with
    | .halt v => some (m,v,[])
    | .read i => (runFor P n (m i :: h) m).map (push (true,i))
    | .write i v => (runFor P n (v :: h) (fun j => if j = i then v else m j)).map (push (false,i))

/-- The full run. There is no result if the program does not halt. -/
def run (P : Program a w R) (m : Mem a w) : Option (Result a w R) :=
  if h : ∃ n, (P.runFor n [] m).isSome then P.runFor (Nat.find h) [] m else none

theorem runFor_succ (P : Program a w R) (n : ℕ) (h : List (Word w)) (m : Mem a w)
    (s : Result a w R) (hs : P.runFor n h m = some s) : P.runFor (n+1) h m = some s := by
  induction n generalizing h m s with
  | zero => simp [runFor] at hs
  | succ n ih =>
    rw [runFor] at hs ⊢
    cases hp : P h with
    | halt v => simpa only [hp] using hs
    | read i =>
      simp only [hp,Option.map_eq_some_iff] at hs ⊢
      obtain ⟨t,ht,rfl⟩ := hs
      exact ⟨t,ih _ _ _ ht,rfl⟩
    | write i v =>
      simp only [hp,Option.map_eq_some_iff] at hs ⊢
      obtain ⟨t,ht,rfl⟩ := hs
      exact ⟨t,ih _ _ _ ht,rfl⟩

theorem runFor_mono (P : Program a w R) {n k : ℕ} (hk : n ≤ k) {h : List (Word w)}
    {m : Mem a w} {s : Result a w R} (hs : P.runFor n h m = some s) :
    P.runFor k h m = some s := by
  induction k, hk using Nat.le_induction with
  | base => exact hs
  | succ k _ ih => exact P.runFor_succ _ _ _ _ ih

theorem run_eq_some (P : Program a w R) (m : Mem a w) (s : Result a w R) :
    P.run m = some s ↔ ∃ n, P.runFor n [] m = some s := by
  constructor
  · intro h
    unfold run at h
    split at h
    · exact ⟨_,h⟩
    · contradiction
  · rintro ⟨n,hn⟩
    have h : ∃ n, (P.runFor n [] m).isSome := ⟨n,by rw [hn]; rfl⟩
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp (Nat.find_spec h)
    have := P.runFor_mono (Nat.find_min' h (by rw [hn]; rfl)) ht
    rw [run,dif_pos h,ht,← this,hn]

theorem run_eq_none (P : Program a w R) (m : Mem a w) :
    P.run m = none ↔ ∀ n, P.runFor n [] m = none := by
  constructor
  · intro h n
    cases hn : P.runFor n [] m with
    | none => rfl
    | some s => rw [(P.run_eq_some m s).mpr ⟨n,hn⟩] at h; contradiction
  · intro h
    cases hn : P.run m with
    | none => rfl
    | some s =>
      obtain ⟨n,h'⟩ := (P.run_eq_some m s).mp hn
      rw [h n] at h'
      contradiction

/-! ## Cutting a program off -/

/-- The first n steps of a program as a finite tree, with answer d at the cut. -/
def toTree (d : R) (P : Program a w R) : ℕ → List (Word w) → Tree (Word a) (Word w) R
  | 0, _ => .halt d
  | n+1, h =>
    match P h with
    | .halt v => .halt v
    | .read i => .read i (fun v => toTree d P n (v :: h))
    | .write i v => .write i v (toTree d P n (v :: h))

theorem toTree_run (d : R) (P : Program a w R) (n : ℕ) (h : List (Word w)) (m : Mem a w)
    (s : Result a w R) (hs : P.runFor n h m = some s) :
    eval (toTree d P n h) m = (s.1,s.2.1,s.2.2.length) := by
  induction n generalizing h m s with
  | zero => simp [runFor] at hs
  | succ n ih =>
    rw [runFor] at hs
    rw [toTree]
    cases hp : P h with
    | halt v =>
      simp only [hp,Option.some.injEq] at hs
      subst s
      rfl
    | read i =>
      simp only [hp,Option.map_eq_some_iff] at hs
      obtain ⟨t,ht,rfl⟩ := hs
      simp only [eval,ih _ _ _ ht,push,List.length_cons]
    | write i v =>
      simp only [hp,Option.map_eq_some_iff] at hs
      obtain ⟨t,ht,rfl⟩ := hs
      simp only [eval,ih _ _ _ ht,push,List.length_cons]

theorem toTree_cut (d : R) (P : Program a w R) (n : ℕ) (h : List (Word w)) (m : Mem a w)
    (hs : P.runFor n h m = none) : (eval (toTree d P n h) m).2.1 = d := by
  induction n generalizing h m with
  | zero => rfl
  | succ n ih =>
    rw [runFor] at hs
    rw [toTree]
    cases hp : P h with
    | halt v => simp [hp] at hs
    | read i =>
      simp only [hp,Option.map_eq_none_iff] at hs
      exact ih _ _ hs
    | write i v =>
      simp only [hp,Option.map_eq_none_iff] at hs
      exact ih _ _ hs

/-- The longest finite run over all memories. -/
def depth (P : Program a w R) : ℕ :=
  Finset.univ.sup fun m : Mem a w =>
    if h : ∃ n, (P.runFor n [] m).isSome then Nat.find h else 0

theorem runFor_depth (P : Program a w R) (m : Mem a w) : P.runFor P.depth [] m = P.run m := by
  cases hr : P.run m with
  | none => exact (P.run_eq_none m).mp hr _
  | some s =>
    have hr' := hr
    unfold run at hr'
    split at hr'
    · rename_i h
      refine P.runFor_mono ?_ hr'
      have hle := Finset.le_sup (f := fun m : Mem a w =>
        if h : ∃ n, (P.runFor n [] m).isSome then Nat.find h else 0) (Finset.mem_univ m)
      simp only [dif_pos h] at hle
      exact hle
    · contradiction

/-- The finite tree of a program. The answer d is given where the program
would not halt. -/
def compile (d : R) (P : Program a w R) : Tree (Word a) (Word w) R := toTree d P P.depth []

/-- The tree and the program agree on every memory on which the program halts. -/
theorem compile_run (d : R) (P : Program a w R) (m : Mem a w) (s : Result a w R)
    (hs : P.run m = some s) : eval (P.compile d) m = (s.1,s.2.1,s.2.2.length) :=
  toTree_run d P _ _ _ _ ((P.runFor_depth m).trans hs)

theorem compile_cut (d : R) (P : Program a w R) (m : Mem a w) (hs : P.run m = none) :
    (eval (P.compile d) m).2.1 = d :=
  toTree_cut d P _ _ _ ((P.runFor_depth m).trans hs)

end Program

/-- Addresses whose first probe is a read, among those outside `seen`. -/
def firstReads : Trace a → Finset (Word a) → ℕ
  | [], _ => 0
  | (true,i) :: t, seen => (if i ∈ seen then 0 else 1) + firstReads t (insert i seen)
  | (false,i) :: t, seen => firstReads t (insert i seen)

theorem Program.toTree_reads (d : Option Bool) (P : Program a w (Option Bool)) (n : ℕ)
    (h : List (Word w)) (m : Mem a w) (seen : Finset (Word a)) (s : Result a w (Option Bool))
    (hs : P.runFor n h m = some s) :
    countReads (toTree d P n h) m seen = firstReads s.2.2 seen := by
  induction n generalizing h m s seen with
  | zero => simp [runFor] at hs
  | succ n ih =>
    rw [runFor] at hs
    rw [toTree]
    cases hp : P h with
    | halt v =>
      simp only [hp,Option.some.injEq] at hs
      subst s
      rfl
    | read i =>
      simp only [hp,Option.map_eq_some_iff] at hs
      obtain ⟨t,ht,rfl⟩ := hs
      simp only [countReads,ih _ _ _ _ ht,push,firstReads]
    | write i v =>
      simp only [hp,Option.map_eq_some_iff] at hs
      obtain ⟨t,ht,rfl⟩ := hs
      simp only [countReads,ih _ _ _ _ ht,push,firstReads]

theorem Program.compile_reads (d : Option Bool) (P : Program a w (Option Bool))
    (m : Mem a w) (s : Result a w (Option Bool)) (hs : P.run m = some s) :
    countReads (P.compile d) m ∅ = firstReads s.2.2 ∅ :=
  toTree_reads d P _ _ _ _ _ ((P.runFor_depth m).trans hs)

/-! ## Data structures -/

/-- A data structure with a fixed tape. Updates have type U, queries have type
Q and answers have type R. Everything that survives an operation is in the
memory or in the register. -/
structure Machine (U Q R : Type) (a w r : ℕ) where
  initial : Mem a w
  register : Word r
  update : Word r → U → Program a w (Word r)
  query : Word r → Q → Program a w R

variable (M : Machine U Q R a w r)

/-- One update. The last component counts the probes of all updates. -/
def step (s : Snapshot a w r) (u : U) : Option (Snapshot a w r) :=
  ((M.update s.2.1 u).run s.1).map fun t => (t.1,t.2.1,s.2.2 + t.2.2.length)

/-- All updates in order. There is no result once an update does not halt. -/
def exec (l : List U) : Option (Snapshot a w r) :=
  l.foldl (fun o u => o.bind fun s => step M s u) (some (M.initial,M.register,0))

/-- Answer and probes of a query after the given updates. -/
def ask (l : List U) (q : Q) : Option (R × Trace a) :=
  (exec M l).bind fun s => ((M.query s.2.1 q).run s.1).map fun t => t.2

/-- Number of probes of the updates, infinite if one of them does not halt. -/
def work (l : List U) : ℝ≥0∞ := (exec M l).elim ⊤ fun s => (s.2.2 : ℝ≥0∞)

/-- Number of probes of the query, infinite if there is no answer. -/
def queryWork (l : List U) (q : Q) : ℝ≥0∞ :=
  (ask M l q).elim ⊤ fun t => (t.2.length : ℝ≥0∞)

/-- The query halts with an acceptable answer. -/
def Answers (l : List U) (q : Q) (ok : R → Prop) : Prop := ∃ t, ask M l q = some t ∧ ok t.1

private theorem fold_none (l : List U) :
    l.foldl (fun (o : Option (Snapshot a w r)) u => o.bind fun s => step M s u) none = none := by
  induction l with
  | nil => rfl
  | cons u l ih => exact ih

theorem exec_prefix {l l' : List U} (h : l <+: l') (h' : exec M l' ≠ none) :
    exec M l ≠ none := by
  obtain ⟨b,rfl⟩ := h
  intro hn
  apply h'
  unfold exec at hn ⊢
  rw [List.foldl_append,hn,fold_none]

/-! ## The finite trees of a data structure -/

/-- The updates performed by the finite trees. -/
def treeRun (l : List U) : Snapshot a w r :=
  l.foldl (fun s u =>
    let t := eval ((M.update s.2.1 u).compile s.2.1) s.1
    (t.1,t.2.1,s.2.2 + t.2.2)) (M.initial,M.register,0)

/-- Answer and cost of the finite tree of a query. -/
def treeAsk (d : R) (l : List U) (q : Q) : R × ℕ :=
  let s := treeRun M l
  (eval ((M.query s.2.1 q).compile d) s.1).2

theorem treeRun_eq {l : List U} {s : Snapshot a w r} (h : exec M l = some s) :
    treeRun M l = s := by
  unfold exec at h
  unfold treeRun
  generalize (M.initial,M.register,0) = s₀ at h ⊢
  induction l generalizing s₀ with
  | nil => exact Option.some.inj h
  | cons u l ih =>
    rw [List.foldl_cons,Option.bind_some] at h
    rw [List.foldl_cons]
    cases hs : step M s₀ u with
    | none => rw [hs,fold_none] at h; contradiction
    | some t =>
      rw [hs] at h
      unfold step at hs
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hs
      rw [Program.compile_run _ _ _ _ hv]
      exact ih _ h

theorem treeAsk_eq (d : R) {l : List U} {q : Q} {t : R × Trace a} (h : ask M l q = some t) :
    treeAsk M d l q = (t.1,t.2.length) := by
  obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
  unfold treeAsk
  rw [treeRun_eq M hs]
  dsimp only
  rw [Program.compile_run _ _ _ _ hv]

/-! ## Measurability -/

variable [MeasurableSpace T]

/-- Every value of f is an event. We use this for countable types only. -/
def Observable {α : Type} (f : T → α) : Prop := ∀ v, MeasurableSet {z | f z = v}

/-- The costs and the answers on every fixed input are measurable. The bounds
on expected probe cost use only these statistics of the random tape. -/
structure Statistics (F : T → Machine U Q R a w r) : Prop where
  work : ∀ l, Measurable fun z => work (F z) l
  queryWork : ∀ l q, Measurable fun z => CellProbe.queryWork (F z) l q
  answers : ∀ l q (ok : R → Prop), MeasurableSet {z | Answers (F z) l q ok}

/-- A natural condition on single steps that implies `Statistics`. The initial
state, and the next action after any fixed register, input and finite
sequence of replies, are random variables. -/
structure Randomized (F : T → Machine U Q R a w r) : Prop where
  initial : Observable fun z => (F z).initial
  register : Observable fun z => (F z).register
  update : ∀ s u h, Observable fun z => (F z).update s u h
  query : ∀ s q h, Observable fun z => (F z).query s q h

instance [Countable R] : Countable (Action a w R) := by
  let f : Action a w R → R ⊕ Word a ⊕ (Word a × Word w) := fun
    | .halt v => .inl v
    | .read i => .inr (.inl i)
    | .write i v => .inr (.inr (i,v))
  apply Function.Injective.countable (f := f)
  intro x y h
  cases x <;> cases y <;> simp_all [f]

section observable
variable {α β : Type}

theorem Observable.const (v : α) : Observable fun _ : T => v := fun _ => MeasurableSet.const _

theorem Observable.set [Countable α] {f : T → α} (hf : Observable f) (p : α → Prop) :
    MeasurableSet {z | p (f z)} := by
  have h : {z | p (f z)} = ⋃ v ∈ {v | p v}, {z | f z = v} := by
    ext z
    simp
  rw [h]
  exact MeasurableSet.biUnion (Set.to_countable _) fun v _ => hf v

theorem Observable.bind [Countable α] {f : T → α} (hf : Observable f) {g : α → T → β}
    (hg : ∀ v, Observable (g v)) : Observable fun z => g (f z) z := by
  intro y
  have h : {z | g (f z) z = y} = ⋃ v, {z | f z = v} ∩ {z | g v z = y} := by
    ext z
    simp
  rw [h]
  exact MeasurableSet.iUnion fun v => (hf v).inter (hg v y)

theorem Observable.map [Countable α] {f : T → α} (hf : Observable f) (g : α → β) :
    Observable fun z => g (f z) := fun y => hf.set fun v => g v = y

theorem Observable.measurable [Countable α] [MeasurableSpace β] {f : T → α}
    (hf : Observable f) (g : α → β) : Measurable fun z => g (f z) :=
  fun s _ => hf.set fun v => g v ∈ s

end observable

theorem observable_run [Countable R] {P : T → Program a w R}
    (hP : ∀ h, Observable fun z => P z h) (m : Mem a w) : Observable fun z => (P z).run m := by
  have hf : ∀ n h m, Observable fun z => (P z).runFor n h m := by
    intro n
    induction n with
    | zero => exact fun _ _ => Observable.const _
    | succ n ih =>
      intro h m
      refine (hP h).bind (g := fun A z => match A with
        | .halt v => some (m,v,[])
        | .read i => ((P z).runFor n (m i :: h) m).map (push (true,i))
        | .write i v => ((P z).runFor n (v :: h)
            (fun j => if j = i then v else m j)).map (push (false,i))) ?_
      intro A
      cases A with
      | halt v => exact Observable.const _
      | read i => exact (ih _ _).map _
      | write i v => exact (ih _ _).map _
  intro v
  cases v with
  | none =>
    simp only [Program.run_eq_none,Set.setOf_forall]
    exact MeasurableSet.iInter fun n => hf n [] m none
  | some s =>
    simp only [Program.run_eq_some,Set.setOf_exists]
    exact MeasurableSet.iUnion fun n => hf n [] m (some s)

namespace Randomized
variable {F : T → Machine U Q R a w r} (hF : Randomized F)
include hF

theorem exec (l : List U) : Observable fun z => exec (F z) l := by
  have h : ∀ (l : List U) (o : T → Option (Snapshot a w r)), Observable o →
      Observable fun z => l.foldl (fun o u => o.bind fun s => step (F z) s u) (o z) := by
    intro l
    induction l with
    | nil => exact fun o ho => ho
    | cons u l ih =>
      intro o ho
      refine ih (fun z => (o z).bind fun s => step (F z) s u) ?_
      refine ho.bind (g := fun v z => v.bind fun s => step (F z) s u) ?_
      intro v
      cases v with
      | none => exact Observable.const _
      | some s =>
        exact (observable_run (fun h => hF.update s.2.1 u h) s.1).map
          (fun o => o.map fun t => (t.1,t.2.1,s.2.2 + t.2.2.length))
  refine h l (fun z => some ((F z).initial,(F z).register,0)) ?_
  exact hF.initial.bind (g := fun m z => some (m,(F z).register,0)) fun m =>
    hF.register.map fun z => some (m,z,0)

theorem ask [Countable R] (l : List U) (q : Q) : Observable fun z => ask (F z) l q := by
  refine (hF.exec l).bind (g := fun v z => v.bind fun s =>
    (((F z).query s.2.1 q).run s.1).map fun t => t.2) ?_
  intro v
  cases v with
  | none => exact Observable.const _
  | some s => exact (observable_run (fun h => hF.query s.2.1 q h) s.1).map (fun o => o.map fun t => t.2)

theorem work (l : List U) : Measurable fun z => work (F z) l :=
  (hF.exec l).measurable fun o => o.elim ⊤ fun s => (s.2.2 : ℝ≥0∞)

theorem statistics [Countable R] : Statistics F :=
  ⟨hF.work,
   fun l q => (hF.ask l q).measurable fun o => o.elim ⊤ fun t => (t.2.length : ℝ≥0∞),
   fun l q ok => (hF.ask l q).set fun o => ∃ t, o = some t ∧ ok t.1⟩

end Randomized

namespace Statistics
variable {F : T → Machine U Q R a w r} (hF : Statistics F)
include hF

variable (μ : Measure T)

theorem halts {l : List U} (h : (∫⁻ z, CellProbe.work (F z) l ∂μ) ≠ ⊤) :
    ∀ᵐ z ∂μ, CellProbe.exec (F z) l ≠ none := by
  filter_upwards [ae_lt_top (hF.work l) h] with z hz hn
  simp [CellProbe.work,hn] at hz

/-- Finite expected work gives the trees the same expected work. -/
theorem tree_work {l : List U} (h : (∫⁻ z, CellProbe.work (F z) l ∂μ) ≠ ⊤) :
    Integrable (fun z => ((treeRun (F z) l).2.2 : ℝ)) μ ∧
    (∫ z, ((treeRun (F z) l).2.2 : ℝ) ∂μ) = (∫⁻ z, CellProbe.work (F z) l ∂μ).toReal := by
  have he : (fun z => (CellProbe.work (F z) l).toReal) =ᵐ[μ]
      fun z => ((treeRun (F z) l).2.2 : ℝ) := by
    filter_upwards [hF.halts μ h] with z hz
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hz
    rw [treeRun_eq _ hs,CellProbe.work,hs]
    simp
  exact ⟨(integrable_toReal_of_lintegral_ne_top (hF.work l).aemeasurable h).congr he,
    (integral_congr_ae he).symm.trans
      (integral_toReal (hF.work l).aemeasurable (ae_lt_top (hF.work l) h))⟩

theorem answers_ae {l : List U} {q : Q} (h : (∫⁻ z, CellProbe.queryWork (F z) l q ∂μ) ≠ ⊤) :
    ∀ᵐ z ∂μ, CellProbe.ask (F z) l q ≠ none := by
  filter_upwards [ae_lt_top (hF.queryWork l q) h] with z hz hn
  simp [CellProbe.queryWork,hn] at hz

/-- Finite expected query time gives the trees the same expected query time. -/
theorem tree_query (d : R) {l : List U} {q : Q}
    (h : (∫⁻ z, CellProbe.queryWork (F z) l q ∂μ) ≠ ⊤) :
    Integrable (fun z => ((treeAsk (F z) d l q).2 : ℝ)) μ ∧
    (∫ z, ((treeAsk (F z) d l q).2 : ℝ) ∂μ) =
      (∫⁻ z, CellProbe.queryWork (F z) l q ∂μ).toReal := by
  have he : (fun z => (CellProbe.queryWork (F z) l q).toReal) =ᵐ[μ]
      fun z => ((treeAsk (F z) d l q).2 : ℝ) := by
    filter_upwards [hF.answers_ae μ h] with z hz
    obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hz
    rw [treeAsk_eq _ _ hs,CellProbe.queryWork,hs]
    simp
  exact ⟨(integrable_toReal_of_lintegral_ne_top (hF.queryWork l q).aemeasurable h).congr he,
    (integral_congr_ae he).symm.trans
      (integral_toReal (hF.queryWork l q).aemeasurable (ae_lt_top (hF.queryWork l q) h))⟩

/-- Up to a null set the trees and the programs answer alike. -/
theorem tree_event (d : R) {l : List U} {q : Q}
    (h : (∫⁻ z, CellProbe.queryWork (F z) l q ∂μ) ≠ ⊤) (ok : R → Prop) :
    {z | Answers (F z) l q ok} =ᵐ[μ] {z | ok (treeAsk (F z) d l q).1} := by
  filter_upwards [hF.answers_ae μ h] with z hz
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hz
  apply propext
  change Answers (F z) l q ok ↔ ok (treeAsk (F z) d l q).1
  rw [treeAsk_eq _ _ hs,Answers,hs]
  simp

theorem tree_answers (d : R) {l : List U} {q : Q}
    (h : (∫⁻ z, CellProbe.queryWork (F z) l q ∂μ) ≠ ⊤) (ok : R → Prop) :
    NullMeasurableSet {z | ok (treeAsk (F z) d l q).1} μ ∧
    μ.real {z | ok (treeAsk (F z) d l q).1} = μ.real {z | Answers (F z) l q ok} :=
  ⟨(hF.answers l q ok).nullMeasurableSet.congr (hF.tree_event μ d h ok),
    (measureReal_congr (hF.tree_event μ d h ok)).symm⟩

end Statistics

/-! ## Averages over the hard input -/

/-- Uniform average of extended nonnegative values. -/
def avg {X : Type} [Fintype X] (f : X → ℝ≥0∞) : ℝ≥0∞ := (Fintype.card X : ℝ≥0∞)⁻¹ * ∑ x, f x

section average
variable {X : Type} [Fintype X]

theorem avg_ne_top {f : X → ℝ≥0∞} (h : avg f ≠ ⊤) (x : X) : f x ≠ ⊤ := by
  intro hx
  apply h
  have hs : ∑ x, f x = ⊤ := ENNReal.sum_eq_top.mpr ⟨x,Finset.mem_univ x,hx⟩
  rw [avg,hs,ENNReal.mul_top]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)

variable [Nonempty X]

theorem avg_const (v : ℝ≥0∞) : avg (fun _ : X => v) = v := by
  have h : (Fintype.card X : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel h (ENNReal.natCast_ne_top _),one_mul]

omit [Nonempty X] in
theorem avg_mono {f g : X → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_left' (Finset.sum_le_sum fun x _ => h x) _

/-- A bound on every input bounds the average. -/
theorem avg_le {f : X → ℝ≥0∞} {v : ℝ≥0∞} (h : ∀ x, f x ≤ v) : avg f ≤ v :=
  (avg_mono h).trans (avg_const v).le

theorem le_avg {f : X → ℝ≥0∞} {v : ℝ≥0∞} (h : ∀ x, v ≤ f x) : v ≤ avg f :=
  (avg_const v).ge.trans (avg_mono h)

omit [Nonempty X] in
theorem avg_integral (μ : Measure T) (f : X → T → ℝ) (g : X → ℝ≥0∞) (hg : ∀ x, g x ≠ ⊤)
    (h : ∀ x, Integrable (f x) μ ∧ (∫ z, f x z ∂μ) = (g x).toReal) :
    Integrable (fun z => Audit.uniform fun x => f x z) μ ∧
    (∫ z, Audit.uniform (fun x => f x z) ∂μ) = (avg g).toReal := by
  unfold Audit.uniform avg
  refine ⟨(integrable_finset_sum _ fun x _ => (h x).1).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ (fun x _ => (h x).1),ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun x _ => hg x),ENNReal.toReal_inv,ENNReal.toReal_natCast]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => (h x).2)

end average

/-- Expected probes of the updates on a uniform input. -/
def expectedWork {X : Type} [Fintype X] (μ : Measure T) (F : T → Machine U Q R a w r)
    (full : X → List U) : ℝ≥0∞ := avg fun x => ∫⁻ z, work (F z) (full x) ∂μ

/-- Expected probes of the query on a uniform input. -/
def expectedQuery {V : Type} [Fintype V] (μ : Measure T) (F : T → Machine U Q R a w r)
    (l : V → List U) (q : V → Q) : ℝ≥0∞ := avg fun v => ∫⁻ z, queryWork (F z) (l v) (q v) ∂μ

/-- Probability over a uniform input and the tape that the query halts with an
acceptable answer. -/
def accuracy {V : Type} [Fintype V] (μ : Measure T) (F : T → Machine U Q R a w r)
    (l : V → List U) (q : V → Q) (ok : V → R → Prop) : ℝ≥0∞ :=
  avg fun v => μ {z | Answers (F z) (l v) (q v) (ok v)}

/-- The updates of the finite trees have the expected work of the programs. -/
theorem transfer_work (μ : Measure T) {F : T → Machine U Q R a w r} (hF : Statistics F)
    {X : Type} [Fintype X] (full : X → List U) (hu : expectedWork μ F full ≠ ⊤) :
    Integrable (fun z => Audit.uniform fun x => ((treeRun (F z) (full x)).2.2 : ℝ)) μ ∧
    (∫ z, Audit.uniform (fun x => ((treeRun (F z) (full x)).2.2 : ℝ)) ∂μ) =
      (expectedWork μ F full).toReal :=
  avg_integral μ _ _ (avg_ne_top hu) fun x => hF.tree_work μ (avg_ne_top hu x)

/-- The finite trees of a randomized data structure have integrable statistics
with the values of the original programs. -/
theorem transfer (μ : Measure T) [IsProbabilityMeasure μ]
    {F : T → Machine U Q R a w r} (hF : Statistics F) {X V : Type} [Fintype X] [Fintype V]
    (full : X → List U) (l : V → List U) (q : V → Q) (ok : V → R → Prop)
    [∀ v b, Decidable (ok v b)] (d : R)
    (hu : expectedWork μ F full ≠ ⊤) (hq : expectedQuery μ F l q ≠ ⊤) :
    (Integrable (fun z => Audit.uniform fun x => ((treeRun (F z) (full x)).2.2 : ℝ)) μ ∧
      (∫ z, Audit.uniform (fun x => ((treeRun (F z) (full x)).2.2 : ℝ)) ∂μ) =
        (expectedWork μ F full).toReal) ∧
    (Integrable (fun z => Audit.uniform fun v => ((treeAsk (F z) d (l v) (q v)).2 : ℝ)) μ ∧
      (∫ z, Audit.uniform (fun v => ((treeAsk (F z) d (l v) (q v)).2 : ℝ)) ∂μ) =
        (expectedQuery μ F l q).toReal) ∧
    (Integrable (fun z => Audit.uniform fun v =>
        if ok v (treeAsk (F z) d (l v) (q v)).1 then (1:ℝ) else 0) μ ∧
      (∫ z, Audit.uniform (fun v =>
        if ok v (treeAsk (F z) d (l v) (q v)).1 then (1:ℝ) else 0) ∂μ) =
        (accuracy μ F l q ok).toReal) := by
  refine ⟨transfer_work μ hF full hu,
    avg_integral μ _ _ (avg_ne_top hq) fun v => hF.tree_query μ d (avg_ne_top hq v),
    avg_integral μ _ _ (fun v => measure_ne_top _ _) fun v => ?_⟩
  obtain ⟨hm,he⟩ := hF.tree_answers μ d (avg_ne_top hq v) (ok v)
  have hi : (fun z => if ok v (treeAsk (F z) d (l v) (q v)).1 then (1:ℝ) else 0) =
      {z | ok v (treeAsk (F z) d (l v) (q v)).1}.indicator fun _ => (1:ℝ) := by
    funext z
    simp only [Set.indicator_apply,Set.mem_setOf_eq]
  rw [hi]
  exact ⟨(Audit.integral_event hm).1,(Audit.integral_event hm).2.trans he⟩

/-! ## Queries that may abort -/

/-- Answer and number of distinct initial reads of the finite tree of a query.
The tree aborts where the program would not halt. -/
def treeFinish (M : Machine U Q (Option Bool) a w r) (l : List U) (q : Q) : Option Bool × ℕ :=
  let s := treeRun M l
  let t := (M.query s.2.1 q).compile none
  ((eval t s.1).2.1,countReads t s.1 ∅)

/-- The query halts, and its answer and its number of distinct initial reads
satisfy ok. -/
def Finishes (M : Machine U Q (Option Bool) a w r) (l : List U) (q : Q)
    (ok : Option Bool → ℕ → Prop) : Prop :=
  ∃ t, ask M l q = some t ∧ ok t.1 (firstReads t.2 ∅)

theorem finishes_iff (M : Machine U Q (Option Bool) a w r) {l : List U} (q : Q)
    {ok : Option Bool → ℕ → Prop} (h0 : ∀ k, ¬ ok none k) (h : exec M l ≠ none) :
    Finishes M l q ok ↔ ok (treeFinish M l q).1 (treeFinish M l q).2 := by
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp h
  unfold Finishes treeFinish ask
  rw [treeRun_eq M hs,hs]
  cases hr : (M.query s.2.1 q).run s.1 with
  | none =>
    simp only [Option.bind_some,hr,Option.map_none,reduceCtorEq,false_and,exists_false,
      Program.compile_cut _ _ _ hr,h0]
  | some t =>
    simp only [Option.bind_some,hr,Option.map_some,Option.some.injEq,exists_eq_left',
      Program.compile_run _ _ _ _ hr,Program.compile_reads _ _ _ _ hr]

/-- Probability over a uniform input and the tape of the event `Finishes`. -/
def finishing {V : Type} [Fintype V] (μ : Measure T) (F : T → Machine U Q (Option Bool) a w r)
    (l : V → List U) (q : V → Q) (ok : V → Option Bool → ℕ → Prop) : ℝ≥0∞ :=
  avg fun v => μ {z | Finishes (F z) (l v) (q v) (ok v)}

/-- For the tail bounds, the relevant additional statistic is the number of
distinct initial reads of a halting query. -/
structure TailStatistics (F : T → Machine U Q (Option Bool) a w r) : Prop
    extends Statistics F where
  finishes : ∀ l q (ok : Option Bool → ℕ → Prop), MeasurableSet {z | Finishes (F z) l q ok}

theorem Randomized.tailStatistics {F : T → Machine U Q (Option Bool) a w r} (hF : Randomized F) :
    TailStatistics F :=
  ⟨hF.statistics, fun l q ok =>
    (hF.ask l q).set fun o => ∃ t, o = some t ∧ ok t.1 (firstReads t.2 ∅)⟩

/-- `transfer` for abortable queries. Here a query may also run forever. Only
the updates need finite expected work. -/
theorem transfer_tail (μ : Measure T) [IsProbabilityMeasure μ]
    {F : T → Machine U Q (Option Bool) a w r} (hF : TailStatistics F) {X V : Type} [Fintype X]
    [Fintype V] (full : X → List U) (l : V → List U) (q : V → Q)
    (ok : V → Option Bool → ℕ → Prop) [∀ v b k, Decidable (ok v b k)]
    (h0 : ∀ v k, ¬ ok v none k) (hl : ∀ v, ∃ x, l v <+: full x)
    (hu : expectedWork μ F full ≠ ⊤) :
    Integrable (fun z => Audit.uniform fun v =>
      if ok v (treeFinish (F z) (l v) (q v)).1 (treeFinish (F z) (l v) (q v)).2
        then (1:ℝ) else 0) μ ∧
    (∫ z, Audit.uniform (fun v =>
      if ok v (treeFinish (F z) (l v) (q v)).1 (treeFinish (F z) (l v) (q v)).2
        then (1:ℝ) else 0) ∂μ) = (finishing μ F l q ok).toReal := by
  refine avg_integral μ _ _ (fun v => measure_ne_top _ _) fun v => ?_
  obtain ⟨x,hx⟩ := hl v
  let S := {z | ok v (treeFinish (F z) (l v) (q v)).1 (treeFinish (F z) (l v) (q v)).2}
  have he : {z | Finishes (F z) (l v) (q v) (ok v)} =ᵐ[μ] S := by
    filter_upwards [hF.toStatistics.halts μ (avg_ne_top hu x)] with z hz
    exact propext (finishes_iff (F z) (q v) (h0 v) (exec_prefix (F z) hx hz))
  have hm : NullMeasurableSet S μ :=
    (hF.finishes (l v) (q v) (ok v)).nullMeasurableSet.congr he
  have hi : (fun z => if ok v (treeFinish (F z) (l v) (q v)).1 (treeFinish (F z) (l v) (q v)).2
      then (1:ℝ) else 0) = S.indicator fun _ => (1:ℝ) := by
    funext z
    simp only [S,Set.indicator_apply,Set.mem_setOf_eq]
  rw [hi]
  exact ⟨(Audit.integral_event hm).1,
    (Audit.integral_event hm).2.trans (measureReal_congr he).symm⟩

end
end CellProbe
