module

public import Hilbert326.Roots

/-! The exact interchange of weighted integer and finite prime sums, after
establishing the residue masses of a summable weight. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Finset

/-- Exact weighted averaging for a function on a finite residue space. -/
theorem weighted_finiteFibers {α β : Type*} [Fintype β] (r : α → β)
    (w : α → ℝ) (f : β → ℝ) (hw : Summable w) (W : ℝ)
    (hW : ∀ b, (∑' a : {a // r a = b}, w a) = W) :
    (∑' a, w a * f (r a)) = W * ∑ b, f b := by
  classical
  let g (b : β) (a : α) := if r a = b then w a * f b else 0
  have hg (b : β) : Summable (g b) := by
    refine ((hw.mul_right (f b)).indicator {a | r a = b}).congr fun a => ?_
    rw [Set.indicator_apply]
    rfl
  calc
    _ = ∑' a, ∑ b, g b a := by
      apply tsum_congr
      intro a
      simp [g]
    _ = ∑ b, ∑' a, g b a := Summable.tsum_finsetSum (fun b _ => hg b)
    _ = ∑ b, W * f b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have he : (∑' a, g b a) = ∑' a : {a // r a = b}, w a * f b := by
        refine Eq.trans ?_ (_root_.tsum_subtype ({a | r a = b} : Set α) (fun a => w a * f b)).symm
        apply tsum_congr
        intro a
        rw [Set.indicator_apply]
        rfl
      rw [he]
      calc
        _ = (∑' a : {a // r a = b}, w a) * f b :=
          (hw.subtype (fun a => r a = b)).tsum_mul_right _
        _ = _ := by rw [hW]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The double-counting identity in the paper, for any finite set of nonzero
moduli and weight with the stated residue masses. -/
theorem weightedRootSum (P : Bivariate) (A : Finset ℕ) (hA : ∀ p ∈ A, p ≠ 0)
    (w : ℤ → ℝ) (hw : Summable w) (T : ℝ)
    (hmass : ∀ (p : ℕ) (hp : p ∈ A) (b : ZMod p),
      (∑' t : {t : ℤ // (t : ZMod p) = b}, w t) = T / p) :
    (∑' t : ℤ, w t * ∑ p : A.attach, (@fiberRoots P p.1.1 ⟨hA p.1.1 p.1.2⟩
      (t : ZMod p.1.1) : ℝ) * Real.log p.1.1) =
    T * ∑ p : A.attach, ((@planePoints P p.1.1 ⟨hA p.1.1 p.1.2⟩).card : ℝ) /
      p.1.1 * Real.log p.1.1 := by
  classical
  let f (p : A.attach) (x : ZMod p.1.1) : ℝ :=
    (@fiberRoots P p.1.1 ⟨hA p.1.1 p.1.2⟩ x : ℝ) * Real.log p.1.1
  have hs (p : A.attach) : Summable (fun t : ℤ => w t * f p (t : ZMod p.1.1)) := by
    have hp : NeZero p.1.1 := ⟨hA p.1.1 p.1.2⟩
    let F : Finset (ZMod p.1.1) := univ
    refine (summable_sum (s := F) (f := fun b : ZMod p.1.1 =>
      fun t : ℤ => if (t : ZMod p.1.1) = b then w t * f p b else 0) (fun b _ => ?_)).congr ?_
    · refine ((hw.mul_right (f p b)).indicator {t : ℤ | (t : ZMod p.1.1) = b}).congr fun t => ?_
      rw [Set.indicator_apply]
      rfl
    · intro t
      simp [F, Finset.sum_apply]
  change (∑' t : ℤ, w t * ∑ p : A.attach, f p (t : ZMod p.1.1)) = _
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun p _ => hs p)]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : NeZero p.1.1 := ⟨hA p.1.1 p.1.2⟩
  rw [weighted_finiteFibers (fun t : ℤ => (t : ZMod p.1.1)) w (f p) hw (T / p.1.1)
    (hmass p.1.1 p.1.2)]
  simp only [f, ← Finset.sum_mul, ← Nat.cast_sum, sum_fiberRoots]
  ring

end Hilbert326.Revised
