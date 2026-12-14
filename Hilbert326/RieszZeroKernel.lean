module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A zero on the critical line contributes a reciprocal-norm Riesz kernel.
Its endpoint difference has a derivative bound with one power of the height,
and a pointwise bound with two powers of the height. -/

@[expose] public noncomputable section

namespace Hilbert326

open Set

/-- The first Dedekind Riesz explicit-formula kernel for one zero. -/
def rieszZeroKernel (ρ : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ)^ρ / (ρ*(1-ρ))

private theorem criticalLine_ne_zero_and_one {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ρ ≠ 0 ∧ 1-ρ ≠ 0 := by
  constructor
  · rintro rfl
    norm_num at hρ
  · intro h
    have h' : ρ = 1 := (sub_eq_zero.mp h).symm
    rw [h', Complex.one_re] at hρ
    norm_num at hρ

/-- On the critical line the endpoint size of the kernel is exact. -/
theorem norm_rieszZeroKernel {ρ : ℂ} (hρ : ρ.re = 1/2) {x : ℝ} (hx : 0 < x) :
    ‖rieszZeroKernel ρ x‖ = Real.sqrt x / (‖ρ‖ * ‖1-ρ‖) := by
  rw [rieszZeroKernel, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    hρ, ← Real.sqrt_eq_rpow]

/-- One derivative cancels the factor of the zero in the denominator. -/
theorem hasDerivAt_rieszZeroKernel {ρ : ℂ} (hρ : ρ.re = 1/2) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rieszZeroKernel ρ) ((x : ℂ)^(ρ-1)/(1-ρ)) x := by
  obtain ⟨h₀,h₁⟩ := criticalLine_ne_zero_and_one hρ
  have hd := (hasDerivAt_ofReal_cpow_const hx.ne' h₀).div_const (ρ*(1-ρ))
  have he : ρ*(x : ℂ)^(ρ-1)/(ρ*(1-ρ)) = (x : ℂ)^(ρ-1)/(1-ρ) := by
    field_simp [h₀, h₁]
  rw [he] at hd
  exact hd

/-- The low-zero difference bound, obtained from the derivative on [a,b]. -/
theorem norm_rieszZeroKernel_sub_le_derivative {ρ : ℂ} (hρ : ρ.re = 1/2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖rieszZeroKernel ρ b - rieszZeroKernel ρ a‖ ≤
      (b-a)/(Real.sqrt a * ‖1-ρ‖) := by
  have h1 := norm_pos_iff.mpr (criticalLine_ne_zero_and_one hρ).2
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt (rieszZeroKernel ρ)
      ((t : ℂ)^(ρ-1)/(1-ρ)) (Icc a b) t :=
    (hasDerivAt_rieszZeroKernel hρ (ha.trans_le ht.1)).hasDerivWithinAt
  have hdb (t : ℝ) (ht : t ∈ Ico a b) :
      ‖(t : ℂ)^(ρ-1)/(1-ρ)‖ ≤ 1/(Real.sqrt a * ‖1-ρ‖) := by
    have ht₀ := ha.trans_le ht.1
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos ht₀, Complex.sub_re, Complex.one_re,
      hρ, show (1/2 : ℝ)-1 = -(1/2) by norm_num, Real.rpow_neg ht₀.le, ← Real.sqrt_eq_rpow]
    rw [← one_div, div_div]
    exact one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.2 ha) h1)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.1) h1.le)
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hd hdb b ⟨hab, le_rfl⟩
  exact h.trans_eq (by ring)

/-- The high-zero difference bound uses only the sum of the endpoint sizes. -/
theorem norm_rieszZeroKernel_sub_le_endpoints {ρ : ℂ} (hρ : ρ.re = 1/2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ‖rieszZeroKernel ρ b - rieszZeroKernel ρ a‖ ≤
      2 * Real.sqrt b / (‖ρ‖ * ‖1-ρ‖) := by
  calc
    _ ≤ ‖rieszZeroKernel ρ b‖ + ‖rieszZeroKernel ρ a‖ := norm_sub_le _ _
    _ = Real.sqrt b / (‖ρ‖ * ‖1-ρ‖) + Real.sqrt a / (‖ρ‖ * ‖1-ρ‖) := by
      rw [norm_rieszZeroKernel hρ ha, norm_rieszZeroKernel hρ (ha.trans_le hab)]
    _ ≤ _ := by
      have h := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hab)
        (mul_nonneg (norm_nonneg ρ) (norm_nonneg (1-ρ)))
      rw [two_mul, add_div]
      exact add_le_add le_rfl h

/-- Both denominators control the index of a unit window, including the first
window and zeros with negative imaginary part. -/
theorem zeroWindow_le_norms {ρ : ℂ} (hρ : ρ.re = 1/2) :
    (⌊|ρ.im|⌋₊ : ℝ) + 1 ≤ 3 * ‖ρ‖ ∧
    (⌊|ρ.im|⌋₊ : ℝ) + 1 ≤ 3 * ‖1-ρ‖ := by
  have hF := Nat.floor_le (abs_nonneg ρ.im)
  have h₁ : (1 : ℝ)/2 ≤ ‖ρ‖ := by
    simpa [hρ, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] using Complex.abs_re_le_norm ρ
  have h₂ : (1 : ℝ)/2 ≤ ‖1-ρ‖ := by
    have hRe : (1-ρ).re = 1/2 := by rw [Complex.sub_re, Complex.one_re, hρ]; norm_num
    simpa [hRe, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] using Complex.abs_re_le_norm (1-ρ)
  have h₁' := Complex.abs_im_le_norm ρ
  have h₂' : |ρ.im| ≤ ‖1-ρ‖ := by
    simpa only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg]
      using Complex.abs_im_le_norm (1-ρ : ℂ)
  exact ⟨by linarith, by linarith⟩

/-- The contribution of a zero to the real part of the logarithmic derivative
difference between 2 and −1. These two points have midpoint 1/2. -/
def rieszLogDerivativeWeight (ρ : ℂ) : ℝ :=
  (((2 : ℂ)-ρ)⁻¹ - ((-1 : ℂ)-ρ)⁻¹).re

theorem rieszLogDerivativeWeight_eq {ρ : ℂ} (hρ : ρ.re = 1/2) :
    rieszLogDerivativeWeight ρ = 3/(9/4 + ρ.im^2) := by
  unfold rieszLogDerivativeWeight
  rw [Complex.sub_re, Complex.inv_re, Complex.inv_re, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, zero_sub, hρ]
  ring

/-- The inverse Riesz denominator is bounded by three times the positive
Hadamard contribution from the same zero. -/
theorem norm_rieszInverseDenominator_le_logDerivativeWeight {ρ : ℂ} (hρ : ρ.re = 1/2) :
    ‖(ρ*(1-ρ))⁻¹‖ ≤ 3 * rieszLogDerivativeWeight ρ := by
  have hden : ρ*(1-ρ) = ((1/4 + ρ.im^2 : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, hρ] <;> ring
  rw [norm_inv, hden, Complex.norm_of_nonneg (by positivity), rieszLogDerivativeWeight_eq hρ,
    ← one_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [sq_nonneg ρ.im]

/-- A bound for the positive logarithmic derivative difference controls the
entire Riesz zero contribution, with multiplicities and without a local count. -/
theorem norm_rieszZeroSeries_le_of_logDerivativeWeight {ι : Type*} (ρ : ι → ℂ)
    (m : ι → ℕ) (hρ : ∀ i, (ρ i).re = 1/2)
    (hs : Summable (fun i => (m i : ℝ) * rieszLogDerivativeWeight (ρ i)))
    {C : ℝ} (hC : (∑' i, (m i : ℝ) * rieszLogDerivativeWeight (ρ i)) ≤ C)
    {x : ℝ} (hx : 0 < x) :
    ‖∑' i, (m i : ℂ) * rieszZeroKernel (ρ i) x‖ ≤ 3 * Real.sqrt x * C := by
  have hb (i : ι) : ‖(m i : ℂ) * rieszZeroKernel (ρ i) x‖ ≤
      (3 * Real.sqrt x) * ((m i : ℝ) * rieszLogDerivativeWeight (ρ i)) := by
    rw [rieszZeroKernel, div_eq_mul_inv, norm_mul, Complex.norm_natCast, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx, hρ i, ← Real.sqrt_eq_rpow]
    calc
      _ ≤ (m i : ℝ) * (Real.sqrt x * (3 * rieszLogDerivativeWeight (ρ i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (norm_rieszInverseDenominator_le_logDerivativeWeight (hρ i)) (Real.sqrt_nonneg _))
          (Nat.cast_nonneg _)
      _ = _ := by ring
  have hnorm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hs.mul_left _)
  calc
    _ ≤ ∑' i, ‖(m i : ℂ) * rieszZeroKernel (ρ i) x‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' i, (3 * Real.sqrt x) * ((m i : ℝ) * rieszLogDerivativeWeight (ρ i)) :=
      hnorm.tsum_le_tsum hb (hs.mul_left _)
    _ = (3 * Real.sqrt x) * (∑' i, (m i : ℝ) * rieszLogDerivativeWeight (ρ i)) :=
      hs.tsum_mul_left _
    _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)

end Hilbert326
