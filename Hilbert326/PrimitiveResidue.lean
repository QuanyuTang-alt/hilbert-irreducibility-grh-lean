module

public import Hilbert326.MonicReduction
public import Hilbert326.ResidueExtension
public import Hilbert326.OrderSaturation
public import Hilbert326.OrderDenominators
public import Hilbert326.GoodReduction

/-! Roots modulo p of the actual integral minimal polynomial of a primitive
element, compared directly with norm-p ideals of its actual number field. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial
open scoped NumberField

/-- The actual monogenic integral order maps into the actual ring of integers. -/
def primitiveOrderMap (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) : AdjoinRoot (minpoly ℤ α) →+* 𝓞 K := by
  let a : 𝓞 K := ⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩
  apply AdjoinRoot.lift (Int.castRingHom (𝓞 K)) a
  apply NumberField.RingOfIntegers.coe_injective
  change (algebraMap (𝓞 K) K) ((minpoly ℤ α).eval₂ (Int.castRingHom (𝓞 K)) a) = 0
  rw [hom_eval₂]
  have he : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) = Int.castRingHom K := by ext z; simp
  rw [he]
  exact minpoly.aeval ℤ α

/-- Evaluation of the integral order is the actual polynomial evaluation. -/
theorem primitiveOrderMap_eval (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (Q : ℤ[X]) :
    (primitiveOrderMap K α hint (AdjoinRoot.mk (minpoly ℤ α) Q) : K) = Polynomial.aeval α Q := by
  let a : 𝓞 K := ⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩
  have hr : (minpoly ℤ α).eval₂ (Int.castRingHom (𝓞 K)) a = 0 := by
    apply NumberField.RingOfIntegers.coe_injective
    rw [hom_eval₂]
    have he : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) = Int.castRingHom K := by ext z; simp
    rw [he]
    exact minpoly.aeval ℤ α
  have H := AdjoinRoot.lift_mk (f := minpoly ℤ α)
    (i := Int.castRingHom (𝓞 K)) (a := a) (h := hr) Q
  change ((AdjoinRoot.lift (Int.castRingHom (𝓞 K)) a hr)
    (AdjoinRoot.mk (minpoly ℤ α) Q) : K) = Polynomial.aeval α Q
  have H' := congrArg (fun x : 𝓞 K => (x : K)) H
  rw [H']
  change (algebraMap (𝓞 K) K) (Q.eval₂ (Int.castRingHom (𝓞 K)) a) = Polynomial.aeval α Q
  rw [hom_eval₂]
  congr 1

/-- The order inclusion is injective by the actual minimal-polynomial kernel. -/
theorem primitiveOrderMap_injective (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) : Function.Injective (primitiveOrderMap K α hint) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨Q, rfl⟩ := AdjoinRoot.mk_surjective x
  apply AdjoinRoot.mk_eq_zero.mpr
  apply (minpoly.isIntegrallyClosed_dvd_iff hint Q).mp
  rw [← primitiveOrderMap_eval K α hint, hx]
  rfl

/-- Every algebraic integer has a nonzero integer multiple in this actual
monogenic order; the multiplier is produced by rational polynomial evaluation. -/
theorem primitiveOrderMap_denominator (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (x : 𝓞 K) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ y : AdjoinRoot (minpoly ℤ α),
      primitiveOrderMap K α hint y = (z : 𝓞 K)*x := by
  have hgen : Algebra.adjoin ℚ {α} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff).mp hprim
  have hev : Function.Surjective (Polynomial.aeval α : ℚ[X] →ₐ[ℚ] K) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hgen
    exact hgen
  obtain ⟨P, hP⟩ := hev (x : K)
  obtain ⟨z, hz, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  have hcast : algebraMap ℤ ℚ = Int.castRingHom ℚ := Subsingleton.elim _ _
  have hQ : Q.map (Int.castRingHom ℚ) = C (z : ℚ) * P := by
    rw [← hcast, he, ← IsScalarTower.algebraMap_smul ℚ z P, smul_eq_C_mul]
    rfl
  refine ⟨z, nonZeroDivisors.ne_zero hz, AdjoinRoot.mk _ Q, ?_⟩
  apply NumberField.RingOfIntegers.coe_injective
  change (primitiveOrderMap K α hint (AdjoinRoot.mk (minpoly ℤ α) Q) : K) =
    (algebraMap (𝓞 K) K) ((z : 𝓞 K)*x)
  rw [primitiveOrderMap_eval]
  change Polynomial.aeval α Q = (algebraMap (𝓞 K) K) ((z : 𝓞 K)*x)
  have hEval : Polynomial.aeval α Q = Polynomial.aeval α (Q.map (Int.castRingHom ℚ)) := by
    rw [← hcast, Polynomial.aeval_map_algebraMap]
  rw [hEval, hQ, map_mul, Polynomial.aeval_C, hP, map_mul, map_intCast]
  rfl

/-- At every prime outside the actual minimal-polynomial discriminant, roots
of that polynomial are counted by norm-p ideals of the actual number field. -/
theorem primitive_minpoly_rootCard_eq_degreeOne (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr) :
    Nat.card {r : ZMod p // (minpoly ℤ α).eval₂ (Int.castRingHom (ZMod p)) r = 0} =
      Hilbert326.degreeOneCount K p := by
  classical
  let q := minpoly ℤ α
  have hq : q.Monic := minpoly.monic hint
  have hbad' : ¬ (p : ℤ) ∣ q.leadingCoeff*q.discr := by simpa only [hq.leadingCoeff, one_mul] using hbad
  have hsep := (separable_mod_prime_of_not_dvd q (minpoly.natDegree_pos hint) p hp hbad').2
  let i := primitiveOrderMap K α hint
  have hi := primitiveOrderMap_injective K α hint
  obtain ⟨z, hz, hzi⟩ := uniform_order_denominator (NumberField.RingOfIntegers.basis K) i
    (primitiveOrderMap_denominator K α hint hprim)
  have hcancel : ∀ {x y : 𝓞 K}, (p : 𝓞 K)*x = (p : 𝓞 K)*y → x = y := by
    intro x y he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) he
  obtain ⟨w, hw, hwi⟩ := exists_primeTo_annihilator i hi p hp
    (integralQuotientMod_reduced q p hp hsep) NumberField.RingOfIntegers.isIntegral hcancel z hz hzi
  let E := (intRootResidueEquiv p q).trans
    ((residueHomEquivOfIndex i hi p hp w hw hwi).symm.trans
      (normPrimeIdealResidueEquiv (K := K) p hp).symm)
  exact Nat.card_congr E

end Hilbert326.Revised
