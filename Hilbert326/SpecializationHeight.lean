module

public import Hilbert326.PrimitiveLogHeight

/-! Height of a specialized polynomial, uniformly for positive and negative parameters. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

/-- Every specialized coefficient has the elementary evaluation height bound. -/
theorem specialize_coeff_norm_le (P : Bivariate) (t : ℤ) (i : ℕ) :
    ‖((specialize P t).coeff i : ℂ)‖ ≤
      ((P.totalDegree : ℝ)+1) * height P * (max 1 |(t : ℝ)|)^P.totalDegree := by
  classical
  let f := (asY P).coeff i
  let d := P.totalDegree
  let v : ℝ := max 1 |(t : ℝ)|
  have hv : 1 ≤ v := le_max_left _ _
  have hv₀ : 0 ≤ v := by linarith
  have hfd : f.natDegree ≤ d := by
    by_cases hf : f = 0
    · simp [hf]
    · have H := (totalDegree_le_iff_row P d).mp le_rfl i hf
      change i + f.natDegree ≤ d at H
      omega
  have hc (j : ℕ) : ‖(f.coeff j : ℂ)‖ ≤ height P := by
    by_cases hj : f.coeff j = 0
    · simp [hj]
    · have H : (f.coeff j).natAbs ≤ height P := by
        change (((asY P).coeff i).coeff j).natAbs ≤ _
        rw [coefficient_pair]
        exact Finset.le_sup (s := P.support) (f := fun m => (P.coeff m).natAbs)
          (MvPolynomial.mem_support_iff.mpr (by rw [← coefficient_pair]; exact hj))
      rw [Complex.norm_intCast]
      exact_mod_cast (show |f.coeff j| ≤ (height P : ℤ) by rw [Int.abs_eq_natAbs]; exact_mod_cast H)
  have he₀ : f.eval₂ (Int.castRingHom ℚ) (t : ℚ) = ((f.eval t : ℤ) : ℚ) :=
    eval₂_at_apply (Int.castRingHom ℚ) t
  have he₁ : f.eval₂ (Int.castRingHom ℂ) (t : ℂ) = ((f.eval t : ℤ) : ℂ) :=
    eval₂_at_apply (Int.castRingHom ℂ) t
  have he : ((specialize P t).coeff i : ℂ) = f.eval₂ (Int.castRingHom ℂ) (t : ℂ) := by
    rw [specialize, coeff_map]
    change ((f.eval₂ (Int.castRingHom ℚ) (t : ℚ) : ℚ) : ℂ) = _
    rw [he₀, he₁, Rat.cast_intCast]
  rw [he, eval₂_eq_sum_range' (Int.castRingHom ℂ) (Nat.lt_succ_of_le hfd)]
  calc
    _ ≤ ∑ j ∈ Finset.range (d+1), ‖((f.coeff j : ℂ) * (t : ℂ)^j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (d+1), (height P : ℝ) * v^d := by
      apply Finset.sum_le_sum
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_pow, Complex.norm_intCast]
      have hp : |(t : ℝ)|^j ≤ v^d :=
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) j).trans (pow_le_pow_right₀ hv hjd)
      exact mul_le_mul (by simpa only [Complex.norm_intCast] using hc j) (by simpa only [Complex.norm_intCast] using hp) (by positivity) (by positivity)
    _ = _ := by simp [v, d]; ring

/-- A logarithmic coefficient bound on the full integer lattice. -/
theorem specialize_log_coeff_le (P : Bivariate) (t : ℤ) (i : ℕ) (hP : P ≠ 0)
    (hi : (specialize P t).coeff i ≠ 0) :
    Real.log ‖((specialize P t).coeff i : ℂ)‖ ≤
      complexity P + (P.totalDegree : ℝ)*Real.log (2+|(t : ℝ)|) := by
  have hH : (0:ℝ) < height P := by exact_mod_cast height_pos P hP
  have hn : 0 < ‖((specialize P t).coeff i : ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast hi)
  have h := Real.log_le_log hn (specialize_coeff_norm_le P t i)
  let d := P.totalDegree
  let v : ℝ := max 1 |(t : ℝ)|
  have hv : 0 < v := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  change Real.log _ ≤ Real.log (((d:ℝ)+1) * height P * v^d) at h
  rw [Real.log_mul (by positivity) (pow_ne_zero _ hv.ne'),
    Real.log_mul (by positivity) hH.ne', Real.log_pow] at h
  have hvlog : Real.log v ≤ Real.log (2+|(t : ℝ)|) := by
    apply Real.log_le_log hv
    exact max_le (by linarith [abs_nonneg (t : ℝ)]) (by linarith)
  have hdlog : Real.log ((d:ℝ)+1) ≤ d := by
    simpa using Real.log_le_sub_one_of_pos (show (0:ℝ) < (d:ℝ)+1 by positivity)
  have hheight : Real.log (height P : ℝ) ≤ Real.log (2*(height P : ℝ)) :=
    Real.log_le_log hH (by linarith)
  have hd₀ : (0:ℝ) ≤ d := by positivity
  unfold complexity
  dsimp [d] at *
  nlinarith [mul_le_mul_of_nonneg_left hvlog hd₀]

end Hilbert326.Revised
