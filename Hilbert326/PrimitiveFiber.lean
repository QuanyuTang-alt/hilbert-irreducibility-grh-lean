module

public import Hilbert326.AffineDegree

/-! The primitive part of the presentation over ℤ[X] and its specialization. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

/-- The content in the parameter, taken in the GCD domain ℤ[X]. -/
def parameterContent (P : Bivariate) : ℤ[X] := (asY P).content

/-- The actual integral bivariate polynomial obtained by removing that content. -/
def primitiveFiber (P : Bivariate) : Bivariate := asYEquiv.symm ((asY P).primPart)

theorem asY_primitiveFiber (P : Bivariate) : asY (primitiveFiber P) = (asY P).primPart :=
  asYEquiv.apply_symm_apply _

theorem asY_content_mul_primitiveFiber (P : Bivariate) :
    asY P = C (parameterContent P) * asY (primitiveFiber P) := by
  rw [asY_primitiveFiber]
  exact (asY P).eq_C_content_mul_primPart

theorem yDegree_primitiveFiber (P : Bivariate) : yDegree (primitiveFiber P) = yDegree P := by
  simp only [yDegree, asY_primitiveFiber, natDegree_primPart]

theorem specialize_primitiveFiber (P : Bivariate) (t : ℤ) :
    specialize P t = C ((parameterContent P).eval₂ (Int.castRingHom ℚ) (t : ℚ)) *
      specialize (primitiveFiber P) t := by
  unfold specialize
  nth_rw 1 [asY_content_mul_primitiveFiber P]
  rw [Polynomial.map_mul, Polynomial.map_C]
  rfl

theorem good_primitiveFiber_iff (P : Bivariate) (t : ℤ)
    (hc : (parameterContent P).eval₂ (Int.castRingHom ℚ) (t : ℚ) ≠ 0) :
    Good P t ↔ Good (primitiveFiber P) t := by
  unfold Good
  rw [specialize_primitiveFiber P t, natDegree_C_mul hc, yDegree_primitiveFiber,
    mul_comm (C _), irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))]

theorem primitiveFiber_totalDegree_le (P : Bivariate) (hP : asY P ≠ 0) :
    (primitiveFiber P).totalDegree ≤ P.totalDegree := by
  have hc : parameterContent P ≠ 0 := content_eq_zero_iff.not.mpr hP
  have hh (i : ℕ) : (asY P).coeff i = parameterContent P * (asY (primitiveFiber P)).coeff i := by
    exact (congrArg (fun f : (ℤ[X])[X] => f.coeff i) (asY_content_mul_primitiveFiber P)).trans
      (coeff_C_mul _)
  apply (totalDegree_le_iff_row _ _).mpr
  intro i hi
  have hi' : (asY P).coeff i ≠ 0 := by rw [hh]; exact mul_ne_zero hc hi
  have hd := (totalDegree_le_iff_row P P.totalDegree).mp le_rfl i hi'
  rw [hh, natDegree_mul hc hi] at hd
  omega

theorem parameterContent_natDegree_le (P : Bivariate) (hP : asY P ≠ 0) :
    (parameterContent P).natDegree ≤ P.totalDegree := by
  have hc : parameterContent P ≠ 0 := content_eq_zero_iff.not.mpr hP
  have hf := (asY P).primPart_ne_zero
  have hlc : (asY (primitiveFiber P)).coeff (yDegree (primitiveFiber P)) ≠ 0 := by
    rw [yDegree, coeff_natDegree, asY_primitiveFiber]
    exact leadingCoeff_ne_zero.mpr hf
  let i := yDegree (primitiveFiber P)
  have hh : (asY P).coeff i = parameterContent P * (asY (primitiveFiber P)).coeff i := by
    exact (congrArg (fun f : (ℤ[X])[X] => f.coeff i) (asY_content_mul_primitiveFiber P)).trans
      (coeff_C_mul _)
  have hd := (totalDegree_le_iff_row P P.totalDegree).mp le_rfl i (by rw [hh]; exact mul_ne_zero hc hlc)
  rw [hh, natDegree_mul hc hlc] at hd
  omega

theorem genericFiber_irreducible_primitive (P : Bivariate)
    (hi : Irreducible (genericFiber P)) : Irreducible (genericFiber (primitiveFiber P)) := by
  let φ : ℤ[X] →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp
      (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
  change Irreducible ((asY P).map φ) at hi
  change Irreducible ((asY (primitiveFiber P)).map φ)
  have hc : parameterContent P ≠ 0 := by
    intro h
    have hz := asY_content_mul_primitiveFiber P
    rw [h, C_0, zero_mul] at hz
    rw [hz, Polynomial.map_zero] at hi
    exact not_irreducible_zero hi
  have hc' : φ (parameterContent P) ≠ 0 := by
    intro hz
    exact hc (hφ (hz.trans (map_zero φ).symm))
  rw [asY_content_mul_primitiveFiber P, Polynomial.map_mul, Polynomial.map_C] at hi
  exact (irreducible_isUnit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc'))).mp hi

end Hilbert326.Revised
