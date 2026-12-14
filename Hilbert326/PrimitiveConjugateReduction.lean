module

public import Hilbert326.CommonComponentReduction

/-! The actual integral primitive polynomial splits into the actual conjugates.
Its separable reduction makes the common-reduction conjugates distinct. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial Finset
open scoped NumberField

/-- The actual integer minimal polynomial of an integral primitive element
splits over the algebraic closure into precisely its actual field embeddings. -/
theorem integralPrimitive_minpoly_prod_embeddings (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤) :
    (minpoly ℤ α).map (Int.castRingHom (AlgebraicClosure ℚ)) =
      ∏ σ : K →ₐ[ℚ] AlgebraicClosure ℚ, (Polynomial.X - Polynomial.C (σ α)) := by
  classical
  let pb := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ α) hprim
  have hgen : pb.gen = α := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hinj : Function.Injective (fun σ : K →ₐ[ℚ] AlgebraicClosure ℚ => σ α) := by
    intro σ τ h
    exact pb.algHom_ext (hgen ▸ h)
  let f := (minpoly ℤ α).map (Int.castRingHom (AlgebraicClosure ℚ))
  have hm : f.Monic := (minpoly.monic hint).map _
  have hr (σ : K →ₐ[ℚ] AlgebraicClosure ℚ) : f.eval (σ α) = 0 := by
    have H := Polynomial.hom_eval₂ (minpoly ℤ α) (algebraMap ℤ K) σ.toRingHom α
    have hz : (minpoly ℤ α).eval₂ (algebraMap ℤ K) α = 0 := minpoly.aeval ℤ α
    rw [hz, map_zero] at H
    have he : σ.toRingHom.comp (algebraMap ℤ K) = Int.castRingHom (AlgebraicClosure ℚ) :=
      Subsingleton.elim _ _
    rw [he] at H
    dsimp only [f]
    rw [Polynomial.eval_map]
    convert H.symm using 1
  have hd : f.natDegree = Fintype.card (K →ₐ[ℚ] AlgebraicClosure ℚ) := by
    rw [AlgHom.card]
    dsimp only [f]
    rw [(minpoly.monic hint).natDegree_map]
    have H := (Field.primitive_element_iff_minpoly_natDegree_eq ℚ α).mp hprim
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint,
      (minpoly.monic hint).natDegree_map] at H
    exact H
  have hdiv : (∏ σ : K →ₐ[ℚ] AlgebraicClosure ℚ, (X-C (σ α))) ∣ f :=
    Fintype.prod_dvd_of_coprime (Polynomial.pairwise_coprime_X_sub_C hinj)
      (fun σ => Polynomial.dvd_iff_isRoot.mpr (hr σ))
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (Polynomial.monic_prod_X_sub_C _ _) hm hdiv
  have hdprod := Polynomial.natDegree_prod_of_monic Finset.univ
    (f := fun σ : K →ₐ[ℚ] AlgebraicClosure ℚ => (X-C (σ α)))
    (fun σ _ => Polynomial.monic_X_sub_C (σ α))
  rw [hdprod]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  exact hd.le

/-- Actual conjugates as algebraic integers in the common algebraic closure. -/
def integralPrimitiveConjugate (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (σ : K →ₐ[ℚ] AlgebraicClosure ℚ) :
    𝓞 (AlgebraicClosure ℚ) :=
  NumberField.RingOfIntegers.mapRingHom σ.toRingHom
    (⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩ : 𝓞 K)

/-- The actual primitive polynomial identity holds already in the common
ring of algebraic integers, so it can be reduced by a noninjective residue map. -/
theorem integralPrimitive_minpoly_prod_integral_conjugates (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤) :
    (minpoly ℤ α).map (Int.castRingHom (𝓞 (AlgebraicClosure ℚ))) =
      ∏ σ : K →ₐ[ℚ] AlgebraicClosure ℚ,
        (Polynomial.X - Polynomial.C (integralPrimitiveConjugate K α hint σ)) := by
  apply Polynomial.map_injective (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
    NumberField.RingOfIntegers.coe_injective
  rw [Polynomial.map_map]
  have he : (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ)).comp
      (Int.castRingHom (𝓞 (AlgebraicClosure ℚ))) = Int.castRingHom (AlgebraicClosure ℚ) :=
    Subsingleton.elim _ _
  rw [he, integralPrimitive_minpoly_prod_embeddings K α hint hprim]
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rfl

/-- Common reduction gives the exact product over the reduced actual conjugates. -/
theorem integralPrimitive_minpoly_prod_reduced_conjugates (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (k : Type*) [Field k] (ρ : 𝓞 (AlgebraicClosure ℚ) →+* k) :
    (minpoly ℤ α).map (Int.castRingHom k) =
      ∏ σ : K →ₐ[ℚ] AlgebraicClosure ℚ,
        (Polynomial.X - Polynomial.C (ρ (integralPrimitiveConjugate K α hint σ))) := by
  have H := congrArg (Polynomial.map ρ) (integralPrimitive_minpoly_prod_integral_conjugates K α hint hprim)
  rw [Polynomial.map_map] at H
  have he : ρ.comp (Int.castRingHom (𝓞 (AlgebraicClosure ℚ))) = Int.castRingHom k :=
    Subsingleton.elim _ _
  rw [he] at H
  simpa only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using H

/-- Outside the actual primitive discriminant, all actual conjugates remain
distinct under one common residue map into any characteristic-p field. -/
theorem integralPrimitive_reduced_conjugates_injective (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p] (ρ : 𝓞 (AlgebraicClosure ℚ) →+* k) :
    Function.Injective (fun σ : K →ₐ[ℚ] AlgebraicClosure ℚ =>
      ρ (integralPrimitiveConjugate K α hint σ)) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hmon := minpoly.monic hint
  have hbad' : ¬ (p : ℤ) ∣ (minpoly ℤ α).leadingCoeff*(minpoly ℤ α).discr := by
    simpa only [hmon.leadingCoeff, one_mul] using hbad
  have H := (separable_mod_prime_of_not_dvd (minpoly ℤ α)
    (minpoly.natDegree_pos hint) p hp hbad').2
  let c : ZMod p →+* k := ZMod.castHom (m := p) dvd_rfl k
  have he : ((minpoly ℤ α).map (Int.castRingHom (ZMod p))).map c =
      (minpoly ℤ α).map (Int.castRingHom k) := by
    rw [Polynomial.map_map]
    exact congrArg (fun f : ℤ →+* k => (minpoly ℤ α).map f) (Subsingleton.elim _ _)
  have hs : ((minpoly ℤ α).map (Int.castRingHom k)).Separable := he ▸ H.map
  rw [integralPrimitive_minpoly_prod_reduced_conjugates K α hint hprim k ρ] at hs
  exact hs.injective_of_prod_X_sub_C

/-- Restricting a common residue map to every actual conjugate of a number
field gives distinct actual number-field residue maps at every good prime. -/
theorem integralPrimitive_restrictions_injective (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p] (ρ : 𝓞 (AlgebraicClosure ℚ) →+* k) :
    Function.Injective (fun σ : K →ₐ[ℚ] AlgebraicClosure ℚ =>
      ρ.comp (NumberField.RingOfIntegers.mapRingHom σ.toRingHom)) := by
  intro σ τ H
  apply integralPrimitive_reduced_conjugates_injective K α hint hprim p hp hbad k ρ
  exact RingHom.congr_fun H (⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩ : 𝓞 K)

/-- Every actual number-field residue map is the restriction of a conjugate
under a fixed common residue map; the roots/product identity supplies the
conjugate inside the proof. -/
theorem integralPrimitive_restrictions_bijective (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p] (ρ : 𝓞 (AlgebraicClosure ℚ) →+* k) :
    Function.Bijective (fun σ : K →ₐ[ℚ] AlgebraicClosure ℚ =>
      ρ.comp (NumberField.RingOfIntegers.mapRingHom σ.toRingHom)) := by
  classical
  refine ⟨integralPrimitive_restrictions_injective K α hint hprim p hp hbad k ρ, ?_⟩
  intro ξ
  let u : 𝓞 K := ⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩
  have hu : (minpoly ℤ α).eval₂ (Int.castRingHom (𝓞 K)) u = 0 := by
    apply NumberField.RingOfIntegers.coe_injective
    change (algebraMap (𝓞 K) K) _ = 0
    rw [Polynomial.hom_eval₂]
    have he : (algebraMap (𝓞 K) K).comp (Int.castRingHom (𝓞 K)) = Int.castRingHom K :=
      Subsingleton.elim _ _
    rw [he]
    exact minpoly.aeval ℤ α
  have H := congrArg ξ hu
  rw [Polynomial.hom_eval₂, map_zero] at H
  have he : ξ.comp (Int.castRingHom (𝓞 K)) = Int.castRingHom k := Subsingleton.elim _ _
  rw [he, ← Polynomial.eval_map,
    integralPrimitive_minpoly_prod_reduced_conjugates K α hint hprim k ρ,
    Polynomial.eval_prod] at H
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at H
  obtain ⟨σ, _, hσ⟩ := Finset.prod_eq_zero_iff.mp H
  refine ⟨σ, ?_⟩
  apply primitive_residue_map_eq_of_eval_eq K α hint hprim p hp hbad k
  exact (sub_eq_zero.mp hσ).symm

end Hilbert326.Revised
