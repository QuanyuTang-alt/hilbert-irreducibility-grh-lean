module

public import Hilbert326.Revised

/-! The squared sinc weight in the counting argument. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

/-- The original smoothing weight, with the removable singularity filled in. -/
def sincWeight (T : ℝ) (t : ℤ) : ℝ :=
  Real.sinc (Real.pi * (((t : ℝ) - T / 2) / T)) ^ 2

theorem sincWeight_nonneg (T : ℝ) (t : ℤ) : 0 ≤ sincWeight T t := by
  exact sq_nonneg _

theorem sincWeight_le_one (T : ℝ) (t : ℤ) : sincWeight T t ≤ 1 := by
  unfold sincWeight
  rw [← one_pow (M := ℝ) 2]
  exact sq_le_sq.2 (by rw [abs_one]; apply Real.abs_sinc_le_one)

/-- The weight is bounded below by the exact constant used in the source. -/
theorem sincWeight_lower (T : ℝ) (t : ℤ) (hT : 0 < T) (ht₀ : 0 ≤ (t : ℝ))
    (ht₁ : (t : ℝ) ≤ T) : 4 / Real.pi ^ 2 ≤ sincWeight T t := by
  let x := Real.pi * (((t : ℝ) - T / 2) / T)
  have habs : |x| ≤ Real.pi / 2 := by
    dsimp [x]
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos hT]
    have h : |(t : ℝ) - T / 2| / T ≤ 1 / 2 :=
      (div_le_iff₀ hT).2 (abs_le.2 ⟨by linarith, by linarith⟩)
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
  change 4 / Real.pi ^ 2 ≤ Real.sinc x ^ 2
  have htwo : (2 / Real.pi)^2 = 4 / Real.pi ^ 2 := by ring
  rw [← htwo]
  apply sq_le_sq.2
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 / Real.pi)]
  by_cases hx : x = 0
  · rw [hx, Real.sinc_zero, abs_one]
    exact (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  · rw [Real.sinc_of_ne_zero hx, abs_div]
    exact (le_div_iff₀ (abs_pos.2 hx)).2 (Real.mul_abs_le_abs_sin habs)

end Hilbert326.Revised
