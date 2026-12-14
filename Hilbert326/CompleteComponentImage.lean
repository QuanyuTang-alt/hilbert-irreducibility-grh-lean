module

public import Hilbert326.PrimitiveConjugateReduction

/-! The complete actual common-reduction image is finite, distinct and
parametrized by the actual coefficient-field residue maps. This proves the
factor product and fixed count, not general absolute irreducibility. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Finset
open scoped NumberField

/-- Actual residue maps of the number field are finite at a good prime,
with exactly the degree of the field over an algebraically closed residue field. -/
theorem primitive_residueMaps_finite_card (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [IsAlgClosed k] [CharP k p] :
    Finite (𝓞 K →+* k) ∧ Nat.card (𝓞 K →+* k) = Module.finrank ℚ K := by
  classical
  obtain ⟨ρ⟩ := exists_common_algebraic_integer_residue k
  have H := integralPrimitive_restrictions_bijective K α hint hprim p hp hbad k ρ
  refine ⟨Finite.of_surjective _ H.2, ?_⟩
  calc
    _ = Nat.card (K →ₐ[ℚ] AlgebraicClosure ℚ) := (Nat.card_congr (Equiv.ofBijective _ H)).symm
    _ = _ := by rw [Nat.card_eq_fintype_card, AlgHom.card]

/-- The actual polynomial image of the residue maps is finite and has exactly
field-degree many distinct members; primitive coefficients produce injectivity. -/
theorem componentResidueImage_finite_card {σ : Type*} (K : Type) [Field K] [NumberField K]
    (q : MvPolynomial σ K) (a : ℤ) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (α : K) (hα : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (w : q.support → ℕ) (hw : α = ∑ s : q.support, (w s : K)*(a : K)*q.coeff s.val)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [IsAlgClosed k] [CharP k p] (ha : (a : k) ≠ 0) :
    (Set.range (componentResiduePolynomial K q a hint k)).Finite ∧
      Nat.card (Set.range (componentResiduePolynomial K q a hint k)) = Module.finrank ℚ K := by
  have H := primitive_residueMaps_finite_card K α hα hprim p hp hbad k
  letI : Finite (𝓞 K →+* k) := H.1
  have hinj := componentResiduePolynomial_injective K q a hint α hα hprim w hw p hp hbad k ha
  exact ⟨Set.finite_range _, (Nat.card_congr (Equiv.ofInjective _ hinj)).symm.trans H.2⟩

/-- The actual factor product is exactly the product over the complete actual
residue image of one component, with no extraneous factorization premise. -/
theorem actualComponent_residueImage_factorization (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) F))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) (hg : g ∈ actualComponentFinset F hF)
    (α : componentCoefficientField (k := ℚ) g) (hα : IsIntegral ℤ α)
    (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (w : (coefficientFieldPolynomial (k := ℚ) g).support → ℕ)
    (hw : α = ∑ s : (coefficientFieldPolynomial (k := ℚ) g).support,
      (w s : componentCoefficientField (k := ℚ) g)*
        ((MonomialOrder.lex.leadingCoeff F : ℤ) : componentCoefficientField (k := ℚ) g)*
        (coefficientFieldPolynomial (k := ℚ) g).coeff s.val)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [IsAlgClosed k] [CharP k p]
    (ha : ((MonomialOrder.lex.leadingCoeff F : ℤ) : k) ≠ 0) :
    ∃ S : Finset (MvPolynomial (Fin 2) k),
      (∀ h, h ∈ S ↔ h ∈ Set.range (actualComponentResiduePolynomial F hF g
        ((mem_actualComponentFinset F hF g).mp hg) k)) ∧
      S.card = Module.finrank ℚ (componentCoefficientField (k := ℚ) g) ∧
      MvPolynomial.map (Int.castRingHom k) F =
        MvPolynomial.C ((MonomialOrder.lex.leadingCoeff F : ℤ) : k)*∏ h ∈ S, h := by
  classical
  let L := componentCoefficientField (k := ℚ) g
  let q := coefficientFieldPolynomial (k := ℚ) g
  let a := MonomialOrder.lex.leadingCoeff F
  let hint := actual_component_coefficientField_integral MonomialOrder.lex F hF g
    ((mem_actualComponentFinset F hF g).mp hg)
  let f := componentResiduePolynomial L q a hint k
  have H := componentResidueImage_finite_card L q a hint α hα hprim w hw p hp hbad k ha
  let S := H.1.toFinset
  have hmem (h : MvPolynomial (Fin 2) k) : h ∈ S ↔ h ∈ Set.range f := H.1.mem_toFinset
  have hcard : S.card = Module.finrank ℚ L := by
    rw [← Set.ncard_eq_toFinset_card _ H.1]
    exact H.2
  refine ⟨S, hmem, hcard, ?_⟩
  obtain ⟨ρ⟩ := exists_common_algebraic_integer_residue k
  have B := integralPrimitive_restrictions_bijective L α hα hprim p hp hbad k ρ
  have hinj := componentResiduePolynomial_injective L q a hint α hα hprim w hw p hp hbad k ha
  let e₁ := Equiv.ofBijective _ B
  let e₂ := Equiv.ofInjective f hinj
  let e₃ : Set.range f ≃ S := Equiv.subtypeEquivRight (fun h => (hmem h).symm)
  let e := e₁.trans (e₂.trans e₃)
  have Hprod := Fintype.prod_equiv e
    (fun σ : L →ₐ[ℚ] AlgebraicClosure ℚ =>
      f (ρ.comp (NumberField.RingOfIntegers.mapRingHom σ.toRingHom)))
    (fun h : S => h.val) (fun _ => rfl)
  have HF := actualComponentFinset_embedding_reduction F hF hir g hg k ρ ha
  change MvPolynomial.map (Int.castRingHom k) F = MvPolynomial.C (a : k)*
    ∏ σ : L →ₐ[ℚ] AlgebraicClosure ℚ, f (ρ.comp (NumberField.RingOfIntegers.mapRingHom σ.toRingHom)) at HF
  rw [Hprod, Finset.prod_coe_sort S (fun h => h)] at HF
  exact HF

/-- Produce the complete finite residue image and exact curve factorization
from the original generic irreducibility hypotheses. The same primitive
coefficient combination and discriminant budget are supplied in this proof. -/
theorem primitiveCurve_complete_residueImage (P : Hilbert326.Bivariate)
    (hY : 0 < Hilbert326.yDegree P) (hi : Irreducible (Hilbert326.genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    let L := componentCoefficientField (k := ℚ) g
    let F := primitiveFiber P
    let hF := (primitiveFiber_irreducible_int P hi).ne_zero
    let a := MonomialOrder.lex.leadingCoeff F
    ∃ α : L, IsIntegral ℤ α ∧ IntermediateField.adjoin ℚ {α} = ⊤ ∧
      (minpoly ℤ α).discr ≠ 0 ∧ Real.log |((minpoly ℤ α).discr : ℝ)| ≤
        24*(P.totalDegree : ℝ)^2*Hilbert326.complexity P ∧
      ∀ (p : ℕ) (hp : p.Prime), ¬ (p : ℤ) ∣ a*(minpoly ℤ α).discr →
        ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p],
          letI : DecidableEq k := Classical.decEq k
          ∃ S : Finset (MvPolynomial (Fin 2) k),
            (∀ h, h ∈ S ↔ h ∈ Set.range (actualComponentResiduePolynomial F hF g hg k)) ∧
            S.card = Module.finrank ℚ L ∧
            MvPolynomial.map (Int.castRingHom k) F = MvPolynomial.C (a : k)*∏ h ∈ S, h ∧
            (letI : Fact p.Prime := ⟨hp⟩;
              (S.filter (fun h => MvPolynomial.map (frobenius k p) h = h)).card =
                Hilbert326.degreeOneCount L p) := by
  classical
  let L := componentCoefficientField (k := ℚ) g
  let F := primitiveFiber P
  let hF := (primitiveFiber_irreducible_int P hi).ne_zero
  let a := MonomialOrder.lex.leadingCoeff F
  let q := coefficientFieldPolynomial (k := ℚ) g
  let hint := actual_component_coefficientField_integral MonomialOrder.lex F hF g hg
  obtain ⟨w, α, hw, hsum, hα, hprim, hdisc, hbudget⟩ :=
    primitive_component_coefficient_generator P hY hi g hg
  refine ⟨α, hα, hprim, hdisc, hbudget, ?_⟩
  intro p hp hbad k _ _ _
  letI : Fact p.Prime := ⟨hp⟩
  have hD : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr := fun h => hbad (dvd_mul_of_dvd_right h a)
  have hA : ¬ (p : ℤ) ∣ a := fun h => hbad (dvd_mul_of_dvd_left h _)
  have hak : (a : k) ≠ 0 := fun h => hA ((CharP.intCast_eq_zero_iff k p a).mp h)
  obtain ⟨S, hS, hc, hprod⟩ := actualComponent_residueImage_factorization F hF
    (primitiveFiber_irreducible_rat P hY hi) g ((mem_actualComponentFinset F hF g).mpr hg)
    α hα hprim w hsum p hp hD k hak
  refine ⟨S, hS, hc, hprod, ?_⟩
  have H := componentResiduePolynomial_fixed_card L q a hint α hα hprim w hsum p hp hD k hak
  let e : {h : Set.range (actualComponentResiduePolynomial F hF g hg k) //
        MvPolynomial.map (frobenius k p) h.val = h.val} ≃
      {h : MvPolynomial (Fin 2) k // h ∈ S.filter
        (fun h => MvPolynomial.map (frobenius k p) h = h)} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun h : MvPolynomial (Fin 2) k => h ∈ Set.range (actualComponentResiduePolynomial F hF g hg k))
      (fun h : MvPolynomial (Fin 2) k => MvPolynomial.map (frobenius k p) h = h)).trans
      (Equiv.subtypeEquivRight (fun h => by
        change (h ∈ Set.range (actualComponentResiduePolynomial F hF g hg k) ∧
          MvPolynomial.map (frobenius k p) h = h) ↔ h ∈ S.filter _
        rw [Finset.mem_filter, hS]))
  have he : Nat.card {h : Set.range (actualComponentResiduePolynomial F hF g hg k) //
      MvPolynomial.map (frobenius k p) h.val = h.val} =
      (S.filter (fun h => MvPolynomial.map (frobenius k p) h = h)).card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact he.symm.trans H

end Hilbert326.Revised
