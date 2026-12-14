module

public import Hilbert326.ResultantDegree
public import Hilbert326.PrimitiveFiber

/-! Specializations removed before the arithmetic averages. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

/-- The parameter polynomial whose integral zeros are removed in the manuscript. -/
def discardPolynomial (P : Bivariate) : ℤ[X] :=
  parameterContent P * (asY (primitiveFiber P)).leadingCoeff * fiberResultant (primitiveFiber P)

theorem discardPolynomial_ne_zero (P : Bivariate) (hi : Irreducible (genericFiber P)) :
    discardPolynomial P ≠ 0 := by
  have hP : asY P ≠ 0 := by
    intro hz
    exact hi.ne_zero (by simp only [genericFiber, hz, Polynomial.map_zero])
  apply mul_ne_zero (mul_ne_zero (content_eq_zero_iff.not.mpr hP) ?_)
    (fiberResultant_ne_zero _ (genericFiber_irreducible_primitive P hi))
  rw [asY_primitiveFiber, leadingCoeff_ne_zero]
  exact (asY P).primPart_ne_zero

theorem discardPolynomial_natDegree_le (P : Bivariate) (hP : asY P ≠ 0) :
    (discardPolynomial P).natDegree ≤ 2 * P.totalDegree ^ 2 + 2 * P.totalDegree := by
  let d := P.totalDegree
  let F := primitiveFiber P
  have hF : F.totalDegree ≤ d := primitiveFiber_totalDegree_le P hP
  have hlc : (asY F).leadingCoeff ≠ 0 := by
    rw [asY_primitiveFiber, leadingCoeff_ne_zero]
    exact (asY P).primPart_ne_zero
  have hlc' := (totalDegree_le_iff_row F d).mp hF (asY F).natDegree (by rwa [coeff_natDegree])
  rw [coeff_natDegree] at hlc'
  have hr : (fiberResultant F).natDegree ≤ 2 * d ^ 2 :=
    (fiberResultant_natDegree_le F).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF 2))
  have hc := parameterContent_natDegree_le P hP
  have hp₁ := natDegree_mul_le (p := parameterContent P) (q := (asY F).leadingCoeff)
  have hp₂ := natDegree_mul_le (p := parameterContent P * (asY F).leadingCoeff) (q := fiberResultant F)
  change (parameterContent P * (asY F).leadingCoeff * fiberResultant F).natDegree ≤ 2*d^2 + 2*d
  omega

/-- The finite discard set, on the entire integer lattice. -/
noncomputable def discardSet (P : Bivariate) : Finset ℤ := (discardPolynomial P).roots.toFinset

theorem discardSet_card_le (P : Bivariate) (hP : asY P ≠ 0) :
    (discardSet P).card ≤ 2 * P.totalDegree ^ 2 + 2 * P.totalDegree :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (discardPolynomial_natDegree_le P hP))

theorem specialize_off_discardSet (P : Bivariate) (hi : Irreducible (genericFiber P))
    (t : ℤ) (ht : t ∉ discardSet P) :
    (Good P t ↔ Good (primitiveFiber P) t) ∧
    (specialize (primitiveFiber P) t).natDegree = yDegree P ∧
    (specialize (primitiveFiber P) t).Separable := by
  have hn : (discardPolynomial P).eval t ≠ 0 := by
    intro hz
    apply ht
    exact Multiset.mem_toFinset.mpr ((mem_roots (discardPolynomial_ne_zero P hi)).2 hz)
  have hnQ : (discardPolynomial P).eval₂ (Int.castRingHom ℚ) (t : ℚ) ≠ 0 := by
    have he : (discardPolynomial P).eval₂ (Int.castRingHom ℚ) (t : ℚ) =
        (((discardPolynomial P).eval t : ℤ) : ℚ) := eval₂_at_apply (Int.castRingHom ℚ) t
    rw [he]
    exact_mod_cast hn
  simp only [discardPolynomial, eval₂_mul, mul_ne_zero_iff] at hnQ
  refine ⟨good_primitiveFiber_iff P t hnQ.1.1, ?_⟩
  simpa only [yDegree_primitiveFiber] using separable_specialize (primitiveFiber P) t hnQ.1.2 hnQ.2

end Hilbert326.Revised
