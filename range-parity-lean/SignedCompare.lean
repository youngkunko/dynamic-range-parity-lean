import SignedFinite

/-!
# Instantiation for the V6 hard distribution

The sparsity, header, and overflow estimates use the original parameters.
The signed batch argument uses a collision fraction of 1/4096.
-/

noncomputable section
namespace RangeParity.Online.Params
open Finset Moment RangeParityQuadratic RangeParityQuadratic.Good
open scoped Classical

variable (p : Params) {A : ℕ}

private theorem signed_header_size (i : p.Ix) (pair : A*A+1 ≤ 2^p.W) :
    Fintype.card (p.Header A p.capQ i) *
      (1 + ((2^(Numeric.b p.W (p.batchSize i)) + 1)^(p.scale^11) *
        2^(Numeric.c p.W (p.batchSize i)) * 2^(Numeric.b p.W (p.batchSize i)))) ≤
        2^(p.width i) := by
  simp only [Header, Publication.J, Encoding.Slots, Fintype.card_option, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Publication.n, ← p.factorQ i]
  rw [Nat.add_comm _ 1]
  exact Numeric.pack p.zlb p.cap_le pair (p.rpos i)

/-- The finite theorem uses classical equality of edge names. Its label
enumeration and the concrete enumeration coincide by uniqueness. -/
private abbrev signedLabelsFT (A D O : Type) [Fintype A] [Fintype D] [Fintype O] (t : ℕ) :
    Fintype (Game.Labels A D O t) := inferInstance

set_option maxHeartbeats 2000000 in
private theorem signedCompareFT (i : p.Ix) [ft : Fintype (p.Padded i)] (pair : A*A+1 ≤ 2^p.W)
    (part : p.Padded i → p.Header A p.capQ i)
    (word : p.Padded i → ℕ → Option (Fin A))
    (run : p.Header A p.capQ i → p.PairedQ i →
      Bridge.Query (Fin A) (Publication.n p.capQ A) p.capQ)
    (hsafe : ∀ j y, (run j y).safe)
    (hsize : ∀ x, ((range (Publication.n p.capQ A)).filter fun u => word x u ≠ none).card ≤
      p.width i * p.scale^10)
    (havg : (1/4:ℝ) ≤ mean fun x => mean fun y =>
      let H : Bridge.History (Fin A) := ⟨word x, fun u => decide
        (u ∈ Uniform.marks part word (Publication.n p.capQ A) p.scale (p.width i) p.spos x)⟩
      Good.pathSign (Paired.src p.B (p.level_lt i)) (Paired.odd p.B (p.level_lt i)) x y *
        (if (Good.paid H (run (part x) y)).card ≤ p.allowance
         then Good.answer H (run (part x) y) else 0)) :
    False := by
  have hft : ft = signedLabelsFT (Paired.A p.B (p.half i)) (Paired.D p.B) (Paired.O p.B (p.half i))
      (p.half i) := Subsingleton.elim _ _
  subst ft
  letI : Fintype (p.Padded i) := signedLabelsFT (Paired.A p.B (p.half i)) (Paired.D p.B)
    (Paired.O p.B (p.half i)) (p.half i)
  let joined := fun (j : p.Header A p.capQ i) (b : Fin (p.batchSize i) → p.PairedQ i) =>
    Good.batch (fun a => run j (b a))
  have safe : ∀ j b, (joined j b).safe :=
    fun j b => Good.batch_safe (fun a => run j (b a)) (fun a => hsafe j (b a))
  let F := Uniform.frame part word (Publication.n p.capQ A) p.scale (p.width i)
    p.spos joined safe
  have hW : 4 ≤ p.scale := le_trans (by decide : 4 ≤ 8192) p.slb
  let R : F.Records (p.batchSize i * p.scale^14)
      (Numeric.b p.W (p.batchSize i)) (Numeric.c p.W (p.batchSize i)) := by
    rw [p.factorQ i]
    refine Uniform.frame_records part word _ _ _ p.spos joined safe (by omega)
      ?_ ?_ ?_ (p.signed_header_size i pair)
    · intro x
      convert hsize x using 1
      congr 1
      ext
      simp
    · simp only [Publication.n, Fintype.card_fin, ← p.factorQ i]
      exact Numeric.short (p.batchSize i) p.zlb p.cap_le pair
    · simp only [Publication.n, Fintype.card_fin, ← p.factorQ i]
      exact Numeric.flags (p.batchSize i) p.zlb p.cap_le pair
  have hh : ∀ x, (F.law (F.part x)).H x =
      ⟨word x, fun u => decide
        (u ∈ Uniform.marks part word (Publication.n p.capQ A) p.scale (p.width i) p.spos x)⟩ := by
    intro x
    simp only [F, Uniform.frame, Greedy.marked, Uniform.src_word, Uniform.marks]
  have ht : Even (p.half i) := (show Even (4:ℕ) from ⟨2,rfl⟩).mul_right _
  have hD : Fintype.card (Paired.D p.B) = p.scale^16 := by
    simp only [Paired.D, Fintype.card_prod, Fintype.card_fin, p.power_scale, ← pow_add]
  have hl : 150 ≤ p.levels := (show 150 ≤ 8192 by decide).trans p.many
  have hu : p.levels ≤ p.half i / 2 := by unfold levels half; omega
  have hz := p.zlb
  have hs : 6/(p.scale:ℝ) < (1/16:ℝ)^2 := by
    convert p.gapTail 4 (by decide) (by omega) using 1
    norm_num
  have hgap : 6/(p.scale:ℝ) < (1/4096:ℝ)^2 := by
    convert p.gapTail 1024 (by decide) (by omega) using 1
    norm_num
  have ht' : p.half i ≤ p.scale := by
    have hh' := (p.depth_le i).trans p.zscale
    unfold depth at hh'
    omega
  have hsmall := Paired.small (p.level_lt i) ht' p.spos p.power_scale (p.factorQ i)
    (by norm_num : 0 < (1/4096:ℝ)) (by norm_num) hgap
  refine p.impossible (signedFinite (Paired.src p.B (p.level_lt i))
    (Paired.odd p.B (p.level_lt i)) F run hsafe ?_
    (Paired.fibers p.B (p.level_lt i)) hsmall R
    (Numeric.loss p.zlb (p.rpos i) p.allowance_z) hW p.scale_even ht hD (p.rpos i)
    p.allowance_pos hs (Numeric.exp_bound p.zlb p.cap_le)
    hl hu p.allowance_le)
  simp_rw [hh]
  exact havg

set_option maxHeartbeats 3000000 in
/-- No safe ordered tree at the V6 parameters can attain signed
correlation 1/4 after enforcing the individual query allowance. -/
theorem signedCompareQ [NeZero A] (i : p.Ix) (pair : A*A+1 ≤ 2^p.W)
    (part : p.Padded i → p.Header A p.capQ i)
    (word : p.Padded i → ℕ → Option (Fin A))
    (run : p.Header A p.capQ i → p.PairedQ i →
      Bridge.Query (Fin A) (Publication.n p.capQ A) p.capQ)
    (hsafe : ∀ j y, (run j y).safe)
    (hsize : ∀ x, ((range (Publication.n p.capQ A)).filter fun u => word x u ≠ none).card ≤
      p.width i * p.scale^10)
    (havg : (1/4:ℝ) ≤ mean fun x => mean fun y =>
      let H : Bridge.History (Fin A) := ⟨word x, fun u => decide
        (u ∈ Uniform.marks part word (Publication.n p.capQ A) p.scale (p.width i) p.spos x)⟩
      Good.pathSign (Paired.src p.B (p.level_lt i)) (Paired.odd p.B (p.level_lt i)) x y *
        (if (Good.paid H (run (part x) y)).card ≤ p.allowance
         then Good.answer H (run (part x) y) else 0)) :
    False := by
  exact p.signedCompareFT i pair part word run hsafe hsize havg

end RangeParity.Online.Params
end
