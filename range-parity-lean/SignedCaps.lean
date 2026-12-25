import RangeParityV6

/-!
# Individual charge limits inside a merged simulation

A program remembers the set of slots on which it took a paid first child.
At a leaf it replays every component using words restricted to that set.
On the true path this yields precisely the individual charged sets. On a
trimmed branch every such word is visible on the sampling tape. This
implements individual caps without transmitting anything extra.
-/

namespace RangeParityQuadratic.SignedCaps

open Bridge Good Finset
noncomputable section

variable {α : Type} {n t r : ℕ} {p W : ℝ}

/-- Every component's charges are covered by the true merged charges. -/
theorem paid_subset (H : History α) (qs : Fin r → Query α n t) (j : Fin r) :
    paid H (qs j) ⊆ paid H (batch qs) := by
  induction r with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    rw [batch, merge_paid]
    refine Fin.cases ?_ (fun i => ?_) j
    · exact subset_union_left
    · exact (ih (fun k : Fin r => qs k.succ) i).trans subset_union_right

/-- Blanks in the recorded set are treated as marked. On the true path
the set contains only marked or positive slots. -/
def restricted (w : ℕ → Option α) (D : Finset ℕ) : History α :=
  ⟨fun u => if u ∈ D then w u else none, fun u => decide (u ∈ D)⟩

theorem charged_slot (H : History α) (q : Query α n t) :
    ∀ u ∈ paid H q, H.word u = none → H.mark u = true := by
  induction q with
  | leaf x => simp [paid]
  | skip q ih => exact ih
  | @ask n t old fresh iho ihf =>
    intro u hu
    cases hw : H.word n with
    | none =>
      cases hm : H.mark n with
      | false => exact iho u (by simpa [paid, hw, hm] using hu)
      | true =>
        simp only [paid, hw, hm, if_true, mem_insert] at hu
        rcases hu with rfl | hu
        · exact fun _ => hm
        · exact iho u hu
    | some x =>
      simp only [paid, hw, mem_insert] at hu
      rcases hu with rfl | hu
      · simp [hw]
      · exact ihf x u hu

theorem paid_restricted (H : History α) (D : Finset ℕ) (q : Query α n t)
    (hd : ∀ u ∈ D, H.word u = none → H.mark u = true) (hs : paid H q ⊆ D) :
    paid (restricted H.word D) q = paid H q := by
  induction q with
  | leaf x => rfl
  | skip q ih => exact ih hs
  | @ask n t old fresh iho ihf =>
    cases hw : H.word n with
    | none =>
      cases hm : H.mark n with
      | false =>
        have hn : n ∉ D := fun h => Bool.false_ne_true (hm.symm.trans (hd n h hw))
        have hsub : paid H old ⊆ D := by simpa [paid, hw, hm] using hs
        have hrec := iho hsub
        simp [paid, hw, hm, restricted, hn] at hrec ⊢
        exact hrec
      | true =>
        have hh : n ∈ D ∧ paid H old ⊆ D := by
          simpa [paid, hw, hm, insert_subset_iff] using hs
        have hrec := iho hh.2
        simp [paid, hw, hm, restricted, hh.1] at hrec ⊢
        rw [hrec]
    | some x =>
      have hh : n ∈ D ∧ paid H (fresh x) ⊆ D := by
        simpa [paid, hw, insert_subset_iff] using hs
      have hrec := ihf x hh.2
      simp [paid, hw, restricted, hh.1] at hrec ⊢
      rw [hrec]

/-- Keep the old-correction child intact even if the fresh child would
violate a component's cap. All masking occurs at leaves. -/
def mask : {n : ℕ} → Cancel.Program n → (Finset ℕ → Bool) → Cancel.Program n
  | _, .leaf x, f => .leaf (if f ∅ then x else 0)
  | _, .free q, f => .free (mask q f)
  | n+1, .paid g q z, f => .paid g (mask q fun s => f (insert n s)) (mask z f)

theorem mask_bounded (q : Cancel.Program n) (f : Finset ℕ → Bool) (hs : Cancel.bounded q) :
    Cancel.bounded (mask q f) := by
  induction q generalizing f with
  | leaf x =>
    rw [mask, Cancel.bounded]
    split
    · exact hs
    · simp
  | free q ih => exact ih f hs
  | paid g q z ihq ihz => exact ⟨ihq _ hs.1, ihz _ hs.2⟩

theorem mask_weight (q : Cancel.Program n) (f : Finset ℕ → Bool)
    (p' W : ℝ) (a : ℕ) (bs : List Bool) (s : Cancel.Tape n) :
    Cancel.weight p' W (mask q f) a bs s = Cancel.weight p' W q a bs s := by
  induction q generalizing f a bs with
  | leaf x => rfl
  | free q ih =>
    obtain ⟨hit,s⟩ := s
    exact ih f a (hit :: bs) s
  | paid g q z ihq ihz =>
    obtain ⟨hit,s⟩ := s
    cases a <;> simp only [mask, Cancel.weight, ihq, ihz]

def accept (qs : Fin r → Query α n t) (w : ℕ → Option α) (h : ℕ) (D : Finset ℕ) : Bool :=
  decide (∀ j, (paid (restricted w D) (qs j)).card ≤ h)

theorem accept_true (H : History α) (qs : Fin r → Query α n t) (h : ℕ) :
    accept qs H.word h (paid H (batch qs)) = true ↔ ∀ j, (paid H (qs j)).card ≤ h := by
  rw [accept, decide_eq_true_eq]
  simp_rw [fun j => paid_restricted H _ (qs j) (charged_slot H (batch qs)) (paid_subset H qs j)]

variable [Fintype α]

theorem mask_target (K : Weights.Kernel α p) (W : ℝ) (q : Query α n t)
    (H : History α) (f : Finset ℕ → Bool) (a : ℕ) :
    Cancel.target (mask (program K W q H) f) a =
      if (paid H q).card ≤ a then (if f (paid H q) then answer H q else 0) else 0 := by
  induction q generalizing a f with
  | leaf x => simp [paid, answer, program, mask, Cancel.target]
  | skip q ih => exact ih f a
  | @ask n t old fresh iho ihf =>
    cases hw : H.word n with
    | none =>
      cases hm : H.mark n <;> cases a <;>
        simp [paid, answer, program, mask, Cancel.target, hw, hm, new_slot, iho]
    | some x =>
      cases a <;> simp [paid, answer, program, mask, Cancel.target, hw, new_slot, ihf]

def prog (K : Weights.Kernel α p) (W : ℝ) (qs : Fin r → Query α n t)
    (H : History α) (h : ℕ) : Cancel.Program n :=
  mask (program K W (batch qs) H) (accept qs H.word h)

theorem bounded (K : Weights.Kernel α p) (W : ℝ) (qs : Fin r → Query α n t)
    (H : History α) (h : ℕ) (hs : (batch qs).safe) :
    Cancel.bounded (prog K W qs H h) :=
  mask_bounded _ _ (safe_program K W _ hs H)

theorem weight_eq (K : Weights.Kernel α p) (W : ℝ) (qs : Fin r → Query α n t)
    (H : History α) (h : ℕ) (p' W' : ℝ) (a : ℕ) (bs : List Bool) (s : Cancel.Tape n) :
    Cancel.weight p' W' (prog K W qs H h) a bs s =
      Cancel.weight p' W' (program K W (batch qs) H) a bs s :=
  mask_weight _ _ _ _ _ _ _

theorem target_eq (K : Weights.Kernel α p) (W : ℝ) (qs : Fin r → Query α n t)
    (H : History α) (h : ℕ) :
    Cancel.target (prog K W qs H h) (r*h) =
      ∏ j, if (paid H (qs j)).card ≤ h then answer H (qs j) else 0 := by
  rw [prog, mask_target]
  by_cases hall : ∀ j, (paid H (qs j)).card ≤ h
  · have hc : (paid H (batch qs)).card ≤ r*h := by
      refine (batch_cost H qs).trans ?_
      simpa using (sum_le_sum (s := univ) (fun j _ => hall j))
    rw [if_pos hc, if_pos ((accept_true H qs h).mpr hall), batch_answer]
    exact prod_congr rfl fun j _ => (if_pos (hall j)).symm
  · rw [if_neg (mt (accept_true H qs h).mp hall), ite_self]
    obtain ⟨j,hj⟩ := not_forall.mp hall
    exact (prod_eq_zero (mem_univ j) (if_neg hj)).symm

/-- The actual tape positions with a visible sample. -/
def hits : {n : ℕ} → Cancel.Tape n → Finset ℕ
  | 0, _ => ∅
  | n+1, (hit,s) => if hit then insert n (hits s) else hits s

theorem hits_lt (s : Cancel.Tape n) : ∀ i ∈ hits s, i < n := by
  induction n with
  | zero => simp [hits]
  | succ n ih =>
    obtain ⟨hit,s⟩ := s
    intro i hi
    cases hit with
    | false => exact Nat.lt_succ_of_lt (ih s i (by simpa [hits] using hi))
    | true =>
      simp only [hits, if_true, mem_insert] at hi
      rcases hi with rfl | hi
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (ih s i hi)

/-- Every leaf accessed in the trimmed simulation sees only sampled
slots among its fresh moves. -/
theorem trim_agree (q : Cancel.Program n) (f g : Finset ℕ → Bool)
    (p' : ℝ) (b k : ℕ) (bs : List Bool) (s : Cancel.Tape n)
    (he : ∀ D ⊆ hits s, f D = g D) :
    Cancel.trim p' (mask q f) b k bs s = Cancel.trim p' (mask q g) b k bs s := by
  induction q generalizing f g b k bs with
  | leaf x => simp only [mask, Cancel.trim, he ∅ (empty_subset _)]
  | free q ih =>
    obtain ⟨hit,s⟩ := s
    apply ih f g b k (hit :: bs) s
    intro D hd
    apply he
    cases hit
    · exact hd
    · exact hd.trans (subset_insert _ _)
  | @paid n gate q z ihq ihz =>
    obtain ⟨hit,s⟩ := s
    have ho : ∀ D ⊆ hits s, f D = g D := by
      intro D hd
      apply he
      cases hit
      · exact hd
      · exact hd.trans (subset_insert _ _)
    have hz := fun b k => ihz f g b k (hit :: bs) s ho
    cases hit with
    | false => simp only [mask, Cancel.trim, Bool.false_eq_true, if_false, hz]
    | true =>
      have hf : ∀ D ⊆ hits s, f (insert n D) = g (insert n D) := by
        intro D hd
        apply he
        exact insert_subset_insert n hd
      have hq := fun b k => ihq (fun D => f (insert n D)) (fun D => g (insert n D))
        b k (true :: bs) s hf
      cases b <;> simp only [mask, Cancel.trim, if_true, hq, hz]

open Decoder

/-- Recover just the visible words from the expanded message. -/
def wordOf : ℕ → List (Row α) → ℕ → Option α
  | 0, _, _ => none
  | n+1, ys, i => if i = n then (ys.headD (false, none)).2 else wordOf n ys.tail i

theorem wordOf_hits (K : Weights.Kernel α p) (W : ℝ) (H : History α)
    (bs : List Bool) (s : Cancel.Tape n) :
    ∀ i ∈ hits s, wordOf n (rows K W H bs s) i = H.word i := by
  induction n generalizing bs with
  | zero => simp [hits]
  | succ n ih =>
    obtain ⟨hit,s⟩ := s
    intro i hi
    by_cases he : i = n
    · subst i
      cases hit with
      | false =>
        have hh : n ∈ hits s := by simpa [hits] using hi
        exact (Nat.lt_irrefl _ (hits_lt s _ hh)).elim
      | true => simp [wordOf, rows]
    · have hh : i ∈ hits s := by cases hit <;> simpa [hits, he] using hi
      simp only [wordOf, he, if_false, rows, List.tail_cons]
      exact ih _ s i hh

omit [Fintype α] in
theorem accept_congr (qs : Fin r → Query α n t) (w w' : ℕ → Option α) (h : ℕ)
    (D : Finset ℕ) (he : ∀ i ∈ D, w i = w' i) : accept qs w h D = accept qs w' h D := by
  have hw : restricted w D = restricted w' D := by
    unfold restricted
    congr 1
    funext i
    by_cases hi : i ∈ D
    · simp only [if_pos hi, he i hi]
    · simp only [if_neg hi]
  simp only [accept, hw]

theorem read_mask_trim (K : Weights.Kernel α p) (W : ℝ) (Q : Query α n t)
    (H : History α) (f : Finset ℕ → Bool) (b k : ℕ) (bs : List Bool) (s : Cancel.Tape n) :
    Cancel.trim (1 / W^24) (mask (readProgram Q (rows K W H bs s)) f) b k bs s =
      Cancel.trim (1 / W^24) (mask (program K W Q H) f) b k bs s := by
  induction Q generalizing f b k bs with
  | leaf x => rfl
  | skip q ih =>
    obtain ⟨hit,s⟩ := s
    exact ih f b k (hit :: bs) s
  | @ask j t old fresh iho ihf =>
    obtain ⟨hit,s⟩ := s
    cases hw : H.word j with
    | none =>
      cases hm : H.mark j <;> cases hit <;> cases b <;>
        simp only [readProgram, rows, List.headD_cons, List.tail_cons, hw, hm,
          program, mask, Cancel.trim, Bool.false_eq_true, if_false, if_true, iho]
    | some x =>
      cases hg : gate K W H j bs <;> cases hit <;> cases b <;>
        simp only [readProgram, rows, List.headD_cons, List.tail_cons, hw, hg,
          program, mask, Cancel.trim, Bool.false_eq_true, if_false, if_true, iho, ihf]

def decode (W : ℝ) (qs : Fin r → Query α n t) (h : ℕ) (s : Cancel.Tape n)
    (msg : Message α) : ℝ :=
  match msg with
  | none => 0
  | some ys => Cancel.trim (1 / W^24) (mask (readProgram (batch qs) ys)
      (accept qs (wordOf n ys) h)) (r*h) (2*(r*h)) [] s

theorem correct (K : Weights.Kernel α p) (W : ℝ) (qs : Fin r → Query α n t)
    (H : History α) (h : ℕ) (over : Cancel.Tape n → Bool) (s : Cancel.Tape n) :
    decode W qs h s (send K W H over s) = Simulation.output W (prog K W qs H h) (r*h) over s := by
  unfold send Simulation.output
  cases over s
  · simp only [Bool.false_eq_true, if_false, decode, prog, read_mask_trim]
    apply trim_agree
    intro D hd
    exact accept_congr qs _ _ h D (fun i hi => wordOf_hits K W H [] s i (hd hi))
  · rfl

omit [Fintype α] in
theorem decode_bound (hW : 2 ≤ W) (qs : Fin r → Query α n t) (hQ : (batch qs).safe) (h : ℕ)
    (s : Cancel.Tape n) (msg : Message α) : |decode W qs h s msg| ≤ W^(75*(r*h)) := by
  cases msg with
  | none =>
    have : 0 < W := by linarith
    rw [decode, abs_zero]
    positivity
  | some ys =>
    exact Cancel.magnitude hW _
      (mask_bounded _ _ (read_bounded _ (unit_of_safe _ hQ) ys)) (r*h) [] s

/-- Same packet alphabet as the ordinary merged simulation. -/
theorem compressed_public {I B P : Type} (hW : 2 ≤ W)
    (info : I → P) (K : P → Weights.Kernel α p)
    (Q : P → B → Fin r → Query α n t) (hQ : ∀ a b, (batch (Q a b)).safe) (H : I → History α)
    (h : ℕ) (over : I → Cancel.Tape n → Bool) (s : Cancel.Tape n)
    (L : Finset (P × Message α)) (k : ℕ) (hc : L.card ≤ 2^k)
    (hL : ∀ i, (info i, send (K (info i)) W (H i) (over i) s) ∈ L) :
    ∃ choose : I → Fin (2^k), ∃ g : Fin (2^k) → B → ℝ,
      (∀ j b, |g j b| ≤ W^(75*(r*h))) ∧
      ∀ i b, g (choose i) b = Simulation.output W
        (prog (K (info i)) W (Q (info i) b) (H i) h) (r*h) (over i) s := by
  classical
  obtain ⟨enc⟩ : Nonempty (↥L ↪ Fin (2^k)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe, Fintype.card_fin]; exact hc)
  let packet : I → ↥L :=
    fun i => ⟨(info i, send (K (info i)) W (H i) (over i) s), hL i⟩
  let recover : Fin (2^k) → Option (P × Message α) :=
    Function.extend enc (fun y => some y.val) (fun _ => none)
  let g := fun j b => match recover j with
    | none => (0:ℝ)
    | some (a,msg) => decode W (Q a b) h s msg
  refine ⟨fun i => enc (packet i), g, ?_, ?_⟩
  · intro j b
    unfold g
    split
    · rw [abs_zero]
      have : 0 < W := by linarith
      positivity
    · exact decode_bound hW _ (hQ _ _) _ _ _
  · intro i b
    dsimp only [g]
    rw [show recover (enc (packet i)) = some (packet i).val from
      enc.injective.extend_apply (fun y => some y.val) (fun _ => none) _]
    exact correct _ _ _ _ _ _ _

end
end RangeParityQuadratic.SignedCaps
