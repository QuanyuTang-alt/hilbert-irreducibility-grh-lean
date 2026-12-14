module

public import Hilbert326.ComponentResidue
public import Mathlib.RingTheory.Ideal.GoingUp

/-! Extend an actual residue map through an injective integral ring extension.
The extension is produced by lying-over and an algebraically closed field lift. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

/-- Every residue map to an algebraically closed field extends through an
injective integral extension of domains. No residue extension is assumed. -/
theorem integral_residue_map_extends {A B k : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Field k] [IsAlgClosed k]
    (f : A →+* B) (hf : Function.Injective f) (hint : f.IsIntegral)
    (ρ : A →+* k) : ∃ τ : B →+* k, τ.comp f = ρ := by
  classical
  letI := f.toAlgebra
  letI : Algebra.IsIntegral A B := ⟨hint⟩
  let P := RingHom.ker ρ
  letI : P.IsPrime := RingHom.ker_isPrime ρ
  obtain ⟨Q, hprime, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := B) P (by
      change RingHom.ker f ≤ P
      rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]
      exact bot_le)
  letI : Q.IsPrime := hprime
  have he : Q.comap f = P := hQ
  let R := A ⧸ Q.comap f
  let S := B ⧸ Q
  let ρ' : R →+* k := Ideal.Quotient.lift (Q.comap f) ρ (by
    rw [he]; intro x hx; exact hx)
  letI : Algebra R k := ρ'.toAlgebra
  letI : Algebra R S := Ideal.quotientAlgebra
  letI : Algebra.IsIntegral R S := ⟨RingHom.IsIntegral.quotient f hint⟩
  letI : IsDomain R := inferInstance
  letI : IsDomain S := inferInstance
  have hρ' : Function.Injective ρ' := by
    rintro ⟨x⟩ ⟨y⟩ h
    apply Ideal.Quotient.eq.mpr
    rw [he]
    change ρ (x-y) = 0
    change ρ x = ρ y at h
    rw [map_sub, h, sub_self]
  letI : Module.IsTorsionFree R k := (Module.isTorsionFree_iff_algebraMap_injective).mpr hρ'
  letI : Module.IsTorsionFree R S := (Module.isTorsionFree_iff_algebraMap_injective).mpr
    (Ideal.algebraMap_quotient_injective (I := Q))
  let j : S →ₐ[R] k := IsAlgClosed.lift
  refine ⟨j.toRingHom.comp (Ideal.Quotient.mk Q), ?_⟩
  ext x
  have H := j.commutes (Ideal.Quotient.mk (Q.comap f) x)
  exact H

/-- Every actual residue map of a number field extends through every
embedding into a larger characteristic-zero field. This produces the common
reduction map needed to reduce all actual absolute components together. -/
theorem numberField_residue_map_extends {K E k : Type*} [Field K] [NumberField K]
    [Field E] [Field k] [IsAlgClosed k] (φ : K →+* E)
    (ρ : NumberField.RingOfIntegers K →+* k) :
    ∃ τ : NumberField.RingOfIntegers E →+* k,
      τ.comp (NumberField.RingOfIntegers.mapRingHom φ) = ρ := by
  let f := NumberField.RingOfIntegers.mapRingHom φ
  have hf : Function.Injective f := by
    intro x y h
    apply NumberField.RingOfIntegers.coe_injective
    apply φ.injective
    exact congrArg (fun z : NumberField.RingOfIntegers E => (z : E)) h
  have hi : f.IsIntegral := by
    intro y
    have H := NumberField.RingOfIntegers.isIntegral y
    change (Int.castRingHom (NumberField.RingOfIntegers E)).IsIntegralElem y at H
    have he : f.comp (Int.castRingHom (NumberField.RingOfIntegers K)) =
        Int.castRingHom (NumberField.RingOfIntegers E) := Subsingleton.elim _ _
    rw [← he] at H
    exact RingHom.isIntegralElem.of_comp (Int.castRingHom (NumberField.RingOfIntegers K)) f H
  exact integral_residue_map_extends f hf hi ρ

/-- A common residue map of all algebraic integers exists in every
algebraically closed field. It is produced by integrality and lying-over. -/
theorem exists_common_algebraic_integer_residue (k : Type*) [Field k] [IsAlgClosed k] :
    Nonempty (NumberField.RingOfIntegers (AlgebraicClosure ℚ) →+* k) := by
  obtain ⟨ρ, _⟩ := integral_residue_map_extends
    (Int.castRingHom (NumberField.RingOfIntegers (AlgebraicClosure ℚ)))
    Int.cast_injective (fun x => NumberField.RingOfIntegers.isIntegral x)
    (Int.castRingHom k)
  exact ⟨ρ⟩

end Hilbert326.Revised
