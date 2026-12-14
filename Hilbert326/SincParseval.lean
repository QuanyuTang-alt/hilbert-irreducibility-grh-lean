module

public import Hilbert326.SincWeight

/-! Parseval's identity for a truncated exponential, providing uniform residue masses. -/

public noncomputable section

namespace Hilbert326.Revised

open MeasureTheory Set
open scoped Real Interval

private theorem expInterval (c b : ℝ) :
    (∫ t in -b..b, Complex.exp ((c*t : ℝ) * Complex.I)) =
      (2*b*Real.sinc (c*b) : ℝ) := by
  by_cases hc : c = 0
  · simp [hc, two_mul]
  · have he := intervalIntegral.integral_comp_mul_left
        (a := -b) (b := b) (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) hc
    rw [mul_neg, integral_exp_mul_I_eq_sinc] at he
    rw [he, Complex.real_smul, Complex.ofReal_inv]
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
    push_cast
    field_simp

private def phase (v x : ℝ) : ℂ := Complex.exp ((2*π*v*x : ℝ) * Complex.I)

private theorem norm_phase (v x : ℝ) : ‖phase v x‖ = 1 := by
  simp [phase, Complex.norm_exp]

private def trunc (b v : ℝ) : ℝ → ℂ := (Ioc (-b) b).indicator (phase v)

private theorem norm_sq_trunc (b v x : ℝ) : ‖trunc b v x‖^2 =
    (Ioc (-b) b).indicator (fun _ : ℝ => (1 : ℝ)) x := by
  by_cases hx : x ∈ Ioc (-b) b <;> simp [trunc, hx, norm_phase]

private theorem integral_trunc_sq (b v : ℝ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    (∫ x in (-(1/2) : ℝ)..(1/2), ‖trunc b v x‖^2) = 2*b := by
  have hsub : Ioc (-b) b ⊆ Ioc (-(1/2) : ℝ) (1/2) :=
    fun _ hx => ⟨by linarith [hx.1], hx.2.trans hb'⟩
  simp_rw [norm_sq_trunc]
  rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr hsub, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const]
  simp [two_mul]

private theorem coeff_trunc (b v : ℝ) (hb : 0 < b) (hb' : b ≤ 1/2) (n : ℤ) :
    AddCircle.fourierCoeffOn (by norm_num : (-(1/2) : ℝ) < (1/2)) (trunc b v) n =
      (2*b*Real.sinc (2*π*(v-n)*b) : ℝ) := by
  have hsub : Ioc (-b) b ⊆ Ioc (-(1/2) : ℝ) (1/2) :=
    fun _ hx => ⟨by linarith [hx.1], hx.2.trans hb'⟩
  rw [AddCircle.fourierCoeffOn_eq_integral]
  norm_num only [sub_neg_eq_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num, div_one, one_smul]
  have hperiod : (1/2 : ℝ) - -(1/2 : ℝ) = 1 := by norm_num
  have hfun : (fun x : ℝ => AddCircle.fourier (-n) (x : AddCircle ((1/2 : ℝ) - -(1/2 : ℝ))) • trunc b v x) =
      (Ioc (-b) b).indicator (phase (v-n)) := by
    funext x
    by_cases hx : x ∈ Ioc (-b) b
    · simp only [trunc, indicator_of_mem hx, smul_eq_mul, AddCircle.fourier_coe_apply, hperiod,
        Complex.ofReal_one, div_one, phase]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    · simp [trunc, hx]
  calc
    _ = ∫ x in (-(1/2) : ℝ)..(1/2), (Ioc (-b) b).indicator (phase (v-n)) x := by
      exact congrArg (fun f : ℝ → ℂ => ∫ x in (-(1/2) : ℝ)..(1/2), f x) hfun
    _ = _ := by
      rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.mpr hsub, ← intervalIntegral.integral_of_le (by linarith)]
      exact expInterval (2*π*(v-n)) b

/-- The discrete sinc-squared sum with arbitrary shift and spacing at most one. -/
theorem hasSum_sincShift (l v : ℝ) (hl : 0 < l) (hl' : l ≤ 1) :
    HasSum (fun n : ℤ => Real.sinc (π*l*((n : ℝ)-v))^2) (1/l) := by
  let b := l/2
  have hb : 0 < b := by dsimp [b]; linarith
  have hb' : b ≤ 1/2 := by dsimp [b]; linarith
  let μ := volume.restrict (Ioc (-(1/2) : ℝ) (1/2))
  have hLp : MemLp (trunc b v) 2 μ := by
    have hphase : Continuous (phase v) := by unfold phase; fun_prop
    have hm : Measurable (trunc b v) := hphase.measurable.indicator measurableSet_Ioc
    apply MemLp.of_bound hm.aestronglyMeasurable 1
    filter_upwards [] with x
    by_cases hx : x ∈ Ioc (-b) b <;> simp [trunc, hx, norm_phase]
  have h := AddCircle.hasSum_sq_fourierCoeffOn (by norm_num : (-(1/2) : ℝ) < (1/2)) hLp
  rw [integral_trunc_sq b v hb hb'] at h
  have hco (n : ℤ) : ‖AddCircle.fourierCoeffOn (by norm_num : (-(1/2) : ℝ) < (1/2)) (trunc b v) n‖ ^ 2 =
      l^2 * Real.sinc (π*l*((n : ℝ)-v))^2 := by
    rw [coeff_trunc b v hb hb', Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    have h1 : 2*b = l := by dsimp [b]; ring
    have h2 : 2*π*(v-n)*b = -(π*l*((n : ℝ)-v)) := by dsimp [b]; ring
    rw [h1, h2, Real.sinc_neg]
  simp only [hco] at h
  have hv : ((1/2 : ℝ) - -(1/2 : ℝ))⁻¹ • (2*b) = l := by dsimp [b]; norm_num [smul_eq_mul]; ring
  rw [hv] at h
  have h' := h.mul_left (l^2)⁻¹
  convert h' using 1
  · funext n
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hl.ne'), one_mul]
  · field_simp

end Hilbert326.Revised
