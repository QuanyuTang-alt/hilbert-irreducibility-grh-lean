module

public import Hilbert326.PrimitiveResidue
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.Algebra.Algebra.ZMod

/-! Prime-field roots are exactly the Frobenius-fixed roots in any
characteristic-p extension. These statements use actual roots and maps. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial

/-- Fixed points of Frobenius are precisely the elements of the prime field. -/
theorem frobenius_fixed_iff_primeField (p : ℕ) (hp : p.Prime)
    (k : Type*) [Field k] [CharP k p] (x : k) :
    x ^ p = x ↔ ∃ r : ZMod p, ZMod.castHom (m := p) dvd_rfl k r = x := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← Subfield.mem_bot_iff_pow_eq_self k p, ← ZMod.fieldRange_castHom_eq_bot p]
  rfl

/-- Root bijection with the actual Frobenius-fixed roots over an extension. -/
def frobeniusFixedRootEquiv (p : ℕ) (hp : p.Prime)
    (k : Type*) [Field k] [CharP k p] (f : ℤ[X]) :
    {r : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) r = 0} ≃
      {x : k // f.eval₂ (Int.castRingHom k) x = 0 ∧ x ^ p = x} := by
  letI : Fact p.Prime := ⟨hp⟩
  let c : ZMod p →+* k := ZMod.castHom (m := p) dvd_rfl k
  have he (r : ZMod p) :
      f.eval₂ (Int.castRingHom k) (c r) = c (f.eval₂ (Int.castRingHom (ZMod p)) r) := by
    rw [Polynomial.hom_eval₂]
    have hc : c.comp (Int.castRingHom (ZMod p)) = Int.castRingHom k := Subsingleton.elim _ _
    rw [hc]
  let toFun (r : {r : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) r = 0}) :
      {x : k // f.eval₂ (Int.castRingHom k) x = 0 ∧ x ^ p = x} :=
    ⟨c r.val, by rw [he, r.prop, map_zero],
      (frobenius_fixed_iff_primeField p hp k _).mpr ⟨r.val, rfl⟩⟩
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro r s h
    apply Subtype.ext
    exact c.injective (congrArg Subtype.val h)
  · intro x
    obtain ⟨r, hr⟩ := (frobenius_fixed_iff_primeField p hp k x.val).mp x.prop.2
    have hroot : f.eval₂ (Int.castRingHom (ZMod p)) r = 0 := by
      apply c.injective
      rw [map_zero, ← he, hr]
      exact x.prop.1
    exact ⟨⟨r, hroot⟩, Subtype.ext hr⟩

/-- For the actual integral primitive element, the Frobenius-fixed roots of
its actual minimal polynomial count degree-one ideals at every good prime. -/
theorem primitive_minpoly_frobeniusFixed_card (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p] :
    Nat.card {x : k // (minpoly ℤ α).eval₂ (Int.castRingHom k) x = 0 ∧ x ^ p = x} =
      Hilbert326.degreeOneCount K p := by
  rw [← Nat.card_congr (frobeniusFixedRootEquiv p hp k (minpoly ℤ α))]
  exact primitive_minpoly_rootCard_eq_degreeOne K α hint hprim p hp hbad

/-- Actual multivariate polynomials fixed coefficientwise by Frobenius
have an actual polynomial preimage over the prime field. -/
theorem frobenius_fixed_polynomial_descent {σ : Type*}
    (p : ℕ) (hp : p.Prime) (k : Type*) [Field k] [CharP k p]
    (g : MvPolynomial σ k) (hg : ∀ s, (g.coeff s)^p = g.coeff s) :
    ∃ h : MvPolynomial σ (ZMod p),
      MvPolynomial.map (ZMod.castHom (m := p) dvd_rfl k) h = g := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro x hx
  obtain ⟨s, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hx
  exact (frobenius_fixed_iff_primeField p hp k _).mp (hg s)

end Hilbert326.Revised
