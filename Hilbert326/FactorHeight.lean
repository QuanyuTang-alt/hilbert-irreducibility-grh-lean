module

public import Hilbert326.Statement

/-! The univariate coefficient estimate used in the primitive-part and
specialized-factor height bounds. -/

public noncomputable section

namespace Hilbert326

open Polynomial

/-- Mignotte's inequality for an integral factor, in a form that also permits a
nonprimitive cofactor. The norm on an integer coefficient is taken in ℂ. -/
theorem intFactor_coeff_le (f g h : Polynomial ℤ) (hf : f = g * h) (hh : h ≠ 0)
    (i : ℕ) :
    ‖(g.coeff i : ℂ)‖ ≤ ((g.natDegree.choose i : ℕ) : ℝ) *
      (f.map (Int.castRingHom ℂ)).sum (fun _ a => ‖a‖) := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hφ : Function.Injective φ := Int.cast_injective
  have hgn : (g.map φ).natDegree = g.natDegree := Polynomial.natDegree_map_eq_of_injective hφ _
  have hc := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure
    i (g.map φ) (h.map φ) (Polynomial.one_le_mahlerMeasure_of_ne_zero hh)
  rw [← Polynomial.map_mul, ← hf, hgn, Polynomial.coeff_map] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (Polynomial.mahlerMeasure_le_sum_norm_coeff _) (by positivity))

end Hilbert326
