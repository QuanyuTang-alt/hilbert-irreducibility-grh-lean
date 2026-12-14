module

public import Hilbert326.Statement

/-! The weighted comparison in equations (4)–(6) of the counting argument, at the
level of summable nonnegative weights. The arithmetic and geometric estimates are
the inputs of this auxiliary lemma; the main theorem does not assume them. -/

public noncomputable section

namespace Hilbert326

open Finset

/-- Compare the upper plane average with the lower specialization average. All
integers, including those outside the counting window, carry the baseline mass;
only the finite set `B` requires the positive lower bound on the weight. -/
theorem count_from_weightedComparison (w S E : ℤ → ℝ) (D B : Finset ℤ)
    {X T c eUpper : ℝ} (hX : 0 < X) (hc : 0 < c)
    (hw : Summable w) (hS : Summable fun t => w t * S t)
    (hE : Summable fun t => w t * E t) (hw₀ : ∀ t, 0 ≤ w t)
    (hw₁ : ∀ t, w t ≤ 1) (hwT : ∑' t, w t = T)
    (hB : ∀ t ∈ B, c ≤ w t)
    (hlower : ∀ t : ℤ, X + (if t ∈ B then X else 0) -
      (if t ∈ D then X else 0) - E t ≤ S t)
    (hupper : (∑' t, w t * S t) ≤ T * X + eUpper) :
    (B.card : ℝ) ≤ ((D.card : ℝ) + (eUpper + ∑' t, w t * E t) / X) / c := by
  classical
  let onSet (A : Finset ℤ) (t : ℤ) := if t ∈ A then w t else (0 : ℝ)
  have hs (A : Finset ℤ) : Summable (onSet A) := by
    refine (hw.indicator (A : Set ℤ)).congr fun t => ?_
    rw [Set.indicator_apply]
    rfl
  have hfinite (A : Finset ℤ) : (∑' t, onSet A t) = ∑ t ∈ A, w t := by
    rw [tsum_eq_sum (s := A) (fun t ht => if_neg ht)]
    exact sum_congr rfl fun t ht => if_pos ht
  have hBs : c * (B.card : ℝ) ≤ ∑ t ∈ B, w t := by
    simpa [mul_comm] using (sum_le_sum hB : (∑ _t ∈ B, c) ≤ ∑ t ∈ B, w t)
  have hDs : (∑ t ∈ D, w t) ≤ (D.card : ℝ) := by
    simpa using (sum_le_sum (fun t _ => hw₁ t) : (∑ t ∈ D, w t) ≤ ∑ _t ∈ D, (1 : ℝ))
  let f (t : ℤ) := (w t * X + onSet B t * X) - onSet D t * X - w t * E t
  have hf : Summable f := ((hw.mul_right X).add ((hs B).mul_right X)).sub
    ((hs D).mul_right X) |>.sub hE
  have hle (t : ℤ) : f t ≤ w t * S t := by
    have ht := mul_le_mul_of_nonneg_left (hlower t) (hw₀ t)
    by_cases hb : t ∈ B <;> by_cases hd : t ∈ D <;>
      simp [f, onSet, hb, hd, mul_add, mul_sub] at ht ⊢ <;> linarith
  have hfsum : (∑' t, f t) = T * X + (∑ t ∈ B, w t) * X -
      (∑ t ∈ D, w t) * X - ∑' t, w t * E t := by
    unfold f
    rw [Summable.tsum_sub (((hw.mul_right X).add ((hs B).mul_right X)).sub
        ((hs D).mul_right X)) hE,
      Summable.tsum_sub ((hw.mul_right X).add ((hs B).mul_right X)) ((hs D).mul_right X),
      Summable.tsum_add (hw.mul_right X) ((hs B).mul_right X),
      hw.tsum_mul_right, (hs B).tsum_mul_right, (hs D).tsum_mul_right,
      hwT, hfinite, hfinite]
  have cmp := (hf.tsum_le_tsum hle hS).trans hupper
  rw [hfsum] at cmp
  have hC := mul_le_mul_of_nonneg_right hBs hX.le
  have hD := mul_le_mul_of_nonneg_right hDs hX.le
  apply (le_div_iff₀ hc).2
  have aux : (c * (B.card : ℝ) - (D.card : ℝ)) * X ≤ eUpper + ∑' t, w t * E t := by
    linarith
  have fin := (le_div_iff₀ hX).2 aux
  linarith

end Hilbert326
