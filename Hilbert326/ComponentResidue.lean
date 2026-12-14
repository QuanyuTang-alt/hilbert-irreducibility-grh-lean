module

public import Hilbert326.ActualCoefficientDiscriminant
public import Hilbert326.PrimitiveResidueExtension

/-! Actual normalized reductions of scaled integral component coefficients.
The residue maps and primitive element are genuine objects, not new main
hypotheses. Effective Noether-form production remains a separate obligation. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Polynomial
open scoped NumberField

/-- The actual scaled component polynomial with coefficients in 𝓞K. -/
def integralScaledPolynomial {σ : Type*} (K : Type) [Field K] [NumberField K]
    (q : MvPolynomial σ K) (a : ℤ) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s)) :
    MvPolynomial σ (𝓞 K) :=
  ∑ s ∈ q.support, MvPolynomial.monomial s
    (⟨(a : K)*q.coeff s, (mem_integralClosure_iff ℤ K).mpr (hint s)⟩ : 𝓞 K)

/-- The actual integral polynomial has exactly the original scaled coefficients. -/
theorem integralScaledPolynomial_coeff {σ : Type*} (K : Type) [Field K] [NumberField K]
    (q : MvPolynomial σ K) (a : ℤ) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s)) (s : σ →₀ ℕ) :
    (integralScaledPolynomial K q a hint).coeff s =
      (⟨(a : K)*q.coeff s, (mem_integralClosure_iff ℤ K).mpr (hint s)⟩ : 𝓞 K) := by
  classical
  let u (t : σ →₀ ℕ) : 𝓞 K :=
    ⟨(a : K)*q.coeff t, (mem_integralClosure_iff ℤ K).mpr (hint t)⟩
  change (∑ t ∈ q.support, MvPolynomial.monomial t (u t)).coeff s = u s
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ q.support
  · simp [hs]
  · have hz : u s = 0 := by
      apply NumberField.RingOfIntegers.coe_injective
      change (a : K)*q.coeff s = 0
      rw [MvPolynomial.notMem_support_iff.mp hs, mul_zero]
    simp [hs, hz]

/-- Inclusion into the actual number field gives exactly a times the original polynomial. -/
theorem integralScaledPolynomial_map {σ : Type*} (K : Type) [Field K] [NumberField K]
    (q : MvPolynomial σ K) (a : ℤ) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s)) :
    MvPolynomial.map (algebraMap (𝓞 K) K) (integralScaledPolynomial K q a hint) =
      MvPolynomial.C (a : K)*q := by
  ext s
  rw [MvPolynomial.coeff_map, integralScaledPolynomial_coeff, MvPolynomial.coeff_C_mul]
  rfl

/-- The actual normalized reduction, formed from integral scaled coefficients
and dividing by the nonzero leading scalar in the residue field. -/
def componentResiduePolynomial {σ : Type*} (K : Type) [Field K] [NumberField K]
    (q : MvPolynomial σ K) (a : ℤ) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (k : Type*) [Field k] (ρ : 𝓞 K →+* k) : MvPolynomial σ k :=
  MvPolynomial.C (a : k)⁻¹ * MvPolynomial.map ρ (integralScaledPolynomial K q a hint)

/-- Every coefficient of this actual reduction is the expected residue. -/
theorem componentResiduePolynomial_coeff {σ : Type*} (K : Type) [Field K] [NumberField K]
    (q : MvPolynomial σ K) (a : ℤ) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (k : Type*) [Field k] (ρ : 𝓞 K →+* k) (s : σ →₀ ℕ) :
    (componentResiduePolynomial K q a hint k ρ).coeff s =
      (a : k)⁻¹ * ρ (⟨(a : K)*q.coeff s, (mem_integralClosure_iff ℤ K).mpr (hint s)⟩ : 𝓞 K) := by
  rw [componentResiduePolynomial, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    integralScaledPolynomial_coeff]

/-- The actual reduced coefficient polynomial determines its residue map,
when the actual primitive element is an integer combination of those coefficients. -/
theorem componentResiduePolynomial_injective {σ : Type*} (K : Type) [Field K] [NumberField K]
    (q : MvPolynomial σ K) (a : ℤ) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (α : K) (hα : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (w : q.support → ℕ)
    (hw : α = ∑ s : q.support, (w s : K)*(a : K)*q.coeff s.val)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p] (ha : (a : k) ≠ 0) :
    Function.Injective (componentResiduePolynomial K q a hint k) := by
  classical
  intro ρ τ he
  have hc (s : σ →₀ ℕ) :
      ρ (⟨(a : K)*q.coeff s, (mem_integralClosure_iff ℤ K).mpr (hint s)⟩ : 𝓞 K) =
      τ (⟨(a : K)*q.coeff s, (mem_integralClosure_iff ℤ K).mpr (hint s)⟩ : 𝓞 K) := by
    have H := congrArg (fun f : MvPolynomial σ k => f.coeff s) he
    rw [componentResiduePolynomial_coeff, componentResiduePolynomial_coeff] at H
    exact mul_left_cancel₀ (inv_ne_zero ha) H
  apply primitive_residue_map_eq_of_eval_eq K α hα hprim p hp hbad k
  let u (s : σ →₀ ℕ) : 𝓞 K :=
    ⟨(a : K)*q.coeff s, (mem_integralClosure_iff ℤ K).mpr (hint s)⟩
  let b : 𝓞 K := ⟨α, (mem_integralClosure_iff ℤ K).mpr hα⟩
  have hsum : b = ∑ s : q.support, (w s : 𝓞 K) * u s.val := by
    apply NumberField.RingOfIntegers.coe_injective
    change α = (algebraMap (𝓞 K) K) _
    rw [map_sum]
    simp only [map_mul, map_natCast]
    change α = ∑ s : q.support, (w s : K)*((a : K)*q.coeff s.val)
    simpa only [mul_assoc] using hw
  change ρ b = τ b
  rw [hsum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_mul, map_mul, map_natCast, map_natCast, hc]

/-- Coefficientwise Frobenius on the actual reduced component is obtained
by composing its actual residue map with Frobenius. -/
theorem componentResiduePolynomial_frobenius {σ : Type*} (K : Type) [Field K] [NumberField K]
    (q : MvPolynomial σ K) (a : ℤ) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] (ρ : 𝓞 K →+* k) :
    MvPolynomial.map (frobenius k p) (componentResiduePolynomial K q a hint k ρ) =
      componentResiduePolynomial K q a hint k ((frobenius k p).comp ρ) := by
  rw [componentResiduePolynomial, map_mul, MvPolynomial.map_C, MvPolynomial.map_map]
  rw [map_inv₀, map_intCast]
  rfl

/-- The actual normalized reduced polynomial is Frobenius-fixed exactly
when its actual residue map fixes the actual primitive generator. -/
theorem componentResiduePolynomial_fixed_iff_primitive {σ : Type*}
    (K : Type) [Field K] [NumberField K] (q : MvPolynomial σ K) (a : ℤ)
    (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (α : K) (hα : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (w : q.support → ℕ) (hw : α = ∑ s : q.support, (w s : K)*(a : K)*q.coeff s.val)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p] (ha : (a : k) ≠ 0) (ρ : 𝓞 K →+* k) :
    letI : Fact p.Prime := ⟨hp⟩
    MvPolynomial.map (frobenius k p) (componentResiduePolynomial K q a hint k ρ) =
      componentResiduePolynomial K q a hint k ρ ↔
      (ρ (⟨α, (mem_integralClosure_iff ℤ K).mpr hα⟩ : 𝓞 K))^p =
        ρ (⟨α, (mem_integralClosure_iff ℤ K).mpr hα⟩ : 𝓞 K) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [componentResiduePolynomial_frobenius,
    (componentResiduePolynomial_injective K q a hint α hα hprim w hw p hp hbad k ha).eq_iff]
  exact primitive_residue_frobenius_fixed_iff K α hα hprim p hp hbad k ρ

/-- The actual Frobenius-fixed normalized reductions in the actual residue
image are counted by norm-p ideals of the actual coefficient field. -/
theorem componentResiduePolynomial_fixed_card {σ : Type*}
    (K : Type) [Field K] [NumberField K] (q : MvPolynomial σ K) (a : ℤ)
    (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (α : K) (hα : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (w : q.support → ℕ) (hw : α = ∑ s : q.support, (w s : K)*(a : K)*q.coeff s.val)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type) [Field k] [CharP k p] (ha : (a : k) ≠ 0) :
    letI : Fact p.Prime := ⟨hp⟩
    Nat.card {g : Set.range (componentResiduePolynomial K q a hint k) //
      MvPolynomial.map (frobenius k p) g.val = g.val} = Hilbert326.degreeOneCount K p := by
  letI : Fact p.Prime := ⟨hp⟩
  let e := Equiv.ofInjective (componentResiduePolynomial K q a hint k)
    (componentResiduePolynomial_injective K q a hint α hα hprim w hw p hp hbad k ha)
  let E := e.subtypeEquiv (p := fun ρ => (frobenius k p).comp ρ = ρ)
    (q := fun g => MvPolynomial.map (frobenius k p) g.val = g.val) (by
      intro ρ
      change (frobenius k p).comp ρ = ρ ↔
        MvPolynomial.map (frobenius k p) (componentResiduePolynomial K q a hint k ρ) =
          componentResiduePolynomial K q a hint k ρ
      rw [primitive_residue_frobenius_fixed_iff K α hα hprim p hp hbad k,
        componentResiduePolynomial_fixed_iff_primitive K q a hint α hα hprim w hw p hp hbad k ha ρ])
  exact (Nat.card_congr E).symm.trans
    (primitive_residue_frobeniusFixed_card K α hα hprim p hp hbad k)

/-- Produce a coefficient-indexed integral primitive element, with all
conjugate and actual minimal-polynomial discriminant bounds, for the actual
absolute component from only the original polynomial hypotheses. -/
theorem primitive_component_coefficient_generator (P : Hilbert326.Bivariate)
    (hY : 0 < Hilbert326.yDegree P) (hi : Irreducible (Hilbert326.genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    let L := componentCoefficientField (k := ℚ) g
    let q := coefficientFieldPolynomial (k := ℚ) g
    let a := MonomialOrder.lex.leadingCoeff (primitiveFiber P)
    ∃ w : q.support → ℕ, ∃ α : L,
      (∀ s, w s ≤ (Module.finrank ℚ L)^2) ∧
      α = ∑ s : q.support, (w s : L)*(a : L)*q.coeff s.val ∧
      IsIntegral ℤ α ∧ IntermediateField.adjoin ℚ {α} = ⊤ ∧
      (minpoly ℤ α).discr ≠ 0 ∧
      Real.log |((minpoly ℤ α).discr : ℝ)| ≤
        24*(P.totalDegree : ℝ)^2*Hilbert326.complexity P := by
  classical
  let F := primitiveFiber P
  let L := componentCoefficientField (k := ℚ) g
  let q := coefficientFieldPolynomial (k := ℚ) g
  let a := MonomialOrder.lex.leadingCoeff F
  have hP : Hilbert326.asY P ≠ 0 := by intro hz; apply hi.ne_zero; simp [Hilbert326.genericFiber, hz]
  have hF : F ≠ 0 := (primitiveFiber_irreducible_int P hi).ne_zero
  have ha : a ≠ 0 := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hF
  have hsup : q.support = g.support := by
    have H := MvPolynomial.support_map_of_injective q
      (f := L.subtype) L.subtype_injective
    rw [coefficientFieldPolynomial_map] at H
    exact H.symm
  let u (s : q.support) : L := (a : L)*q.coeff s.val
  let n := Fintype.card q.support
  let e : q.support ≃ Fin n := Fintype.equivFin _
  let v (j : Fin n) := u (e.symm j)
  have hgen : Algebra.adjoin ℚ (Set.range v) = ⊤ := by
    have hr : Set.range v = Set.range u := by
      ext x
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨e.symm j, rfl⟩
      · rintro ⟨s, rfl⟩; exact ⟨e s, by simp [v]⟩
    rw [hr]
    have H := scaled_component_coefficients_generate_algebra g a ha
    have hr' : Set.range u = Set.range (fun s : g.support => (a : L)*q.coeff s.val) := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨⟨s.val, hsup ▸ s.prop⟩, rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨⟨s.val, hsup.symm ▸ s.prop⟩, rfl⟩
    rw [hr']
    exact H
  have hint : ∀ j, IsIntegral ℤ (v j) := fun j =>
    actual_component_coefficientField_integral MonomialOrder.lex F hF g hg (e.symm j).val
  have hconj : ∀ (σ : L →ₐ[ℚ] ℂ) j, ‖σ (v j)‖ ≤ Real.exp (6*Hilbert326.complexity P) := fun σ j =>
    primitive_factor_conjugate_height P hP g hg σ (e.symm j).val
  have hn : n ≤ (P.totalDegree+1)^2 := by
    have hmap : MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F ≠ 0 := by
      exact fun hz => hF (MvPolynomial.map_injective (Int.castRingHom (AlgebraicClosure ℚ))
        Int.cast_injective (by simpa using hz))
    have hd : (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F).totalDegree = F.totalDegree := by
      simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective F
        (f := Int.castRingHom (AlgebraicClosure ℚ)) Int.cast_injective]
    have H := actual_component_support_card_le MonomialOrder.lex _ g hmap hg
    rw [hd] at H
    change Fintype.card q.support ≤ (P.totalDegree+1)^2
    rw [Fintype.card_coe, hsup]
    exact H.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (primitiveFiber_totalDegree_le P hP) 1) 2)
  obtain ⟨m, hm, hint', hprim, hα⟩ := exists_small_integral_primitive_with_height L n v hgen hint
    (Real.exp (6*Hilbert326.complexity P)) (Real.exp_pos _).le hconj
  let W (s : q.support) := m (e s)
  let α : L := ∑ j, (m j : L)*v j
  have hsum : α = ∑ s : q.support, (W s : L)*(a : L)*q.coeff s.val := by
    symm
    exact Fintype.sum_equiv e _ _ (fun s => by simp [W, v, u, mul_assoc])
  have hbound : ∀ σ : L →ₐ[ℚ] ℂ, ‖σ α‖ ≤
      ((P.totalDegree : ℝ)+1)^2*(P.totalDegree : ℝ)^2*Real.exp (6*Hilbert326.complexity P) := by
    intro σ
    exact (hα σ).trans (by
      have hr := primitive_component_degree_le P hY hi g hg
      have hn' : (n : ℝ) ≤ ((P.totalDegree : ℝ)+1)^2 := by exact_mod_cast hn
      have hr' : (Module.finrank ℚ L : ℝ) ≤ P.totalDegree := by exact_mod_cast hr
      gcongr)
  have hdeg := original_degree_complexity P hY
  have hheight := primitive_generator_height_log P.totalDegree (Hilbert326.complexity P)
    hdeg.1 hdeg.2.2 hdeg.2.1
  have H := integralPrimitive_minpoly_discr_budget L α hint' hprim _ hheight.1 hbound
  refine ⟨W, α, fun s => hm (e s), hsum, hint', hprim, H.1, ?_⟩
  have hr : (Module.finrank ℚ L : ℝ) ≤ P.totalDegree := by
    exact_mod_cast primitive_component_degree_le P hY hi g hg
  calc
    _ ≤ 2*(Module.finrank ℚ L : ℝ)^2*(12*Hilbert326.complexity P) :=
      H.2.trans (mul_le_mul_of_nonneg_left hheight.2 (by positivity))
    _ ≤ 2*(P.totalDegree : ℝ)^2*(12*Hilbert326.complexity P) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith [hdeg.2.2])
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) (by norm_num)
    _ = _ := by ring

/-- The actual absolute component's normalized residue polynomial, with
scaled coefficient integrality supplied by its actual factorization. -/
def actualComponentResiduePolynomial (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F))
    (k : Type*) [Field k] (ρ : 𝓞 (componentCoefficientField (k := ℚ) g) →+* k) :
    MvPolynomial (Fin 2) k :=
  componentResiduePolynomial (componentCoefficientField (k := ℚ) g)
    (coefficientFieldPolynomial (k := ℚ) g) (MonomialOrder.lex.leadingCoeff F)
    (actual_component_coefficientField_integral MonomialOrder.lex F hF g hg) k ρ

/-- Consume the original polynomial's actual coefficient primitive element,
discriminant and integral factor coefficients to count fixed reductions in
its actual residue image. No primitive-element or integrality premise is added.
The identification with all absolute reduced components remains separate. -/
theorem primitive_component_actual_residue_fixed_count (P : Hilbert326.Bivariate)
    (hY : 0 < Hilbert326.yDegree P) (hi : Irreducible (Hilbert326.genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    let L := componentCoefficientField (k := ℚ) g
    let hF := (primitiveFiber_irreducible_int P hi).ne_zero
    let a := MonomialOrder.lex.leadingCoeff (primitiveFiber P)
    ∃ α : L, IsIntegral ℤ α ∧ IntermediateField.adjoin ℚ {α} = ⊤ ∧
      (minpoly ℤ α).discr ≠ 0 ∧ Real.log |((minpoly ℤ α).discr : ℝ)| ≤
        24*(P.totalDegree : ℝ)^2*Hilbert326.complexity P ∧
      ∀ (p : ℕ) (hp : p.Prime), ¬ (p : ℤ) ∣ a*(minpoly ℤ α).discr →
        ∀ (k : Type) [Field k] [CharP k p],
          letI : Fact p.Prime := ⟨hp⟩
          Nat.card {h : Set.range (actualComponentResiduePolynomial (primitiveFiber P) hF g hg k) //
            MvPolynomial.map (frobenius k p) h.val = h.val} = Hilbert326.degreeOneCount L p := by
  classical
  let L := componentCoefficientField (k := ℚ) g
  let q := coefficientFieldPolynomial (k := ℚ) g
  let a := MonomialOrder.lex.leadingCoeff (primitiveFiber P)
  let hF := (primitiveFiber_irreducible_int P hi).ne_zero
  obtain ⟨w, α, hw, he, hint, hprim, hdisc, hbudget⟩ :=
    primitive_component_coefficient_generator P hY hi g hg
  refine ⟨α, hint, hprim, hdisc, hbudget, ?_⟩
  intro p hp hbad k _ _
  letI : Fact p.Prime := ⟨hp⟩
  have hDa : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr := fun h => hbad (dvd_mul_of_dvd_right h a)
  have haa : ¬ (p : ℤ) ∣ a := fun h => hbad (dvd_mul_of_dvd_left h _)
  have hak : (a : k) ≠ 0 := fun h => haa ((CharP.intCast_eq_zero_iff k p a).mp h)
  exact componentResiduePolynomial_fixed_card L q a
    (actual_component_coefficientField_integral MonomialOrder.lex (primitiveFiber P) hF g hg)
    α hint hprim w he p hp hDa k hak

end Hilbert326.Revised
