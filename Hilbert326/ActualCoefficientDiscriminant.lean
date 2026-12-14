module

public import Hilbert326.AbsoluteFactorHeight
public import Hilbert326.ComponentGenerators
public import Hilbert326.PrimitiveFieldDiscriminant

/-! The discriminant of the actual absolute-component coefficient field,
with no coefficient-height or generating-tuple hypotheses. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

/-- The actual coefficient field in the rational algebraic closure is a
number field, with its standard rational scalar structure. -/
instance componentNumberField (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) :
    NumberField (componentCoefficientField (k := ℚ) g) := by
  letI := componentCoefficientField_finite (k := ℚ) g
  exact {}

/-- The original positive Y-degree gives positive total degree and the
standing complexity bounds used in the quantitative discriminant theorem. -/
theorem original_degree_complexity (P : Bivariate) (hY : 0 < yDegree P) :
    1 ≤ P.totalDegree ∧ (P.totalDegree : ℝ) ≤ complexity P ∧ 2 ≤ complexity P := by
  have hp : P ≠ 0 := by intro hz; simp [hz, yDegree, asY] at hY
  have hd : yDegree P ≤ P.totalDegree := nested_outer_degree_le P
  have hH : (1 : ℝ) ≤ height P := by exact_mod_cast height_pos P hp
  have hlog : 0 ≤ Real.log (2*(height P : ℝ)) := Real.log_nonneg (by linarith)
  refine ⟨by omega, ?_, ?_⟩ <;> unfold complexity <;> linarith

/-- Every actual absolute factor has coefficient field degree at most the
original polynomial degree, with the original generic irreducibility premises. -/
theorem primitive_component_degree_le (P : Bivariate) (hY : 0 < yDegree P)
    (hi : Irreducible (genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    Module.finrank ℚ (componentCoefficientField (k := ℚ) g) ≤ P.totalDegree := by
  let F := primitiveFiber P
  let Q := MvPolynomial.map (Int.castRingHom ℚ) F
  have hQ : Irreducible Q := primitiveFiber_irreducible_rat P hY hi
  have he : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) Q =
      MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F := by
    rw [MvPolynomial.map_map]
    have hc : (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
        Int.castRingHom (AlgebraicClosure ℚ) := by ext z; simp
    rw [hc]
  have hgQ : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) Q) := he ▸ hg
  have hd := componentCoefficientField_finrank_le_totalDegree MonomialOrder.lex Q hQ g hgQ
  have hqd : Q.totalDegree = F.totalDegree := by
    simp only [Q, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective F
      (f := Int.castRingHom ℚ) Int.cast_injective]
  have hP : asY P ≠ 0 := by intro hz; apply hi.ne_zero; simp [genericFiber, hz]
  exact (hqd ▸ hd).trans (primitiveFiber_totalDegree_le P hP)

/-- The genuine coefficient-field discriminant has the manuscript's quadratic
budget, with the explicit absolute constant 24. -/
theorem primitive_component_discr_budget (P : Bivariate) (hY : 0 < yDegree P)
    (hi : Irreducible (genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    Real.log |(NumberField.discr (componentCoefficientField (k := ℚ) g) : ℝ)| ≤
      24 * (P.totalDegree : ℝ)^2 * complexity P := by
  classical
  let F := primitiveFiber P
  let L := componentCoefficientField (k := ℚ) g
  have hP : asY P ≠ 0 := by intro hz; apply hi.ne_zero; simp [genericFiber, hz]
  have hF : F ≠ 0 := (primitiveFiber_irreducible_int P hi).ne_zero
  let a := MonomialOrder.lex.leadingCoeff F
  have ha : a ≠ 0 := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hF
  let u (s : g.support) : L := (a : L) * (coefficientFieldPolynomial (k := ℚ) g).coeff s.val
  let n := Fintype.card g.support
  let e : g.support ≃ Fin n := Fintype.equivFin _
  let v (j : Fin n) : L := u (e.symm j)
  have hrange : Set.range v = Set.range u := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, rfl⟩
    · rintro ⟨s, rfl⟩; exact ⟨e s, by simp [v]⟩
  have hgen : Algebra.adjoin ℚ (Set.range v) = ⊤ := by
    rw [hrange]
    exact scaled_component_coefficients_generate_algebra g a ha
  have hint : ∀ j, IsIntegral ℤ (v j) := fun j =>
    actual_component_coefficientField_integral MonomialOrder.lex F hF g hg (e.symm j).val
  have hconj : ∀ (σ : L →ₐ[ℚ] ℂ) j, ‖σ (v j)‖ ≤ Real.exp (6*complexity P) := fun σ j =>
    primitive_factor_conjugate_height P hP g hg σ (e.symm j).val
  have hdegree := original_degree_complexity P hY
  have hn : n ≤ (P.totalDegree+1)^2 := by
    have hmap : MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F ≠ 0 := by
      exact fun hz => hF (MvPolynomial.map_injective (Int.castRingHom (AlgebraicClosure ℚ))
        Int.cast_injective (by simpa using hz))
    have hd : (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F).totalDegree = F.totalDegree := by
      simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective F
        (f := Int.castRingHom (AlgebraicClosure ℚ)) Int.cast_injective]
    have H := actual_component_support_card_le MonomialOrder.lex _ g hmap hg
    rw [hd] at H
    change Fintype.card g.support ≤ (P.totalDegree+1)^2
    rw [Fintype.card_coe]
    exact H.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (primitiveFiber_totalDegree_le P hP) 1) 2)
  have H := coefficientField_discr_quadratic_budget L n P.totalDegree v hgen hint
    (complexity P) 6 hdegree.2.2 (by norm_num) hdegree.1 hdegree.2.1 hn
    (primitive_component_degree_le P hY hi g hg) hconj
  have hc : 2*((6:ℝ)+6)=24 := by norm_num
  rw [hc] at H
  exact H

/-- A genuine integral primitive element of the actual coefficient field,
with all its complex conjugates bounded at the original complexity scale. -/
theorem primitive_component_integral_generator (P : Bivariate) (hY : 0 < yDegree P)
    (hi : Irreducible (genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    ∃ α : componentCoefficientField (k := ℚ) g, IsIntegral ℤ α ∧
      IntermediateField.adjoin ℚ {α} = ⊤ ∧
      ∀ σ : componentCoefficientField (k := ℚ) g →ₐ[ℚ] ℂ,
        ‖σ α‖ ≤ ((P.totalDegree : ℝ)+1)^2 * (P.totalDegree : ℝ)^2 * Real.exp (6*complexity P) := by
  classical
  let F := primitiveFiber P
  let L := componentCoefficientField (k := ℚ) g
  have hP : asY P ≠ 0 := by intro hz; apply hi.ne_zero; simp [genericFiber, hz]
  have hF : F ≠ 0 := (primitiveFiber_irreducible_int P hi).ne_zero
  let a := MonomialOrder.lex.leadingCoeff F
  have ha : a ≠ 0 := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hF
  let u (s : g.support) : L := (a : L) * (coefficientFieldPolynomial (k := ℚ) g).coeff s.val
  let n := Fintype.card g.support
  let e : g.support ≃ Fin n := Fintype.equivFin _
  let v (j : Fin n) : L := u (e.symm j)
  have hrange : Set.range v = Set.range u := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨e.symm j, rfl⟩
    · rintro ⟨s, rfl⟩; exact ⟨e s, by simp [v]⟩
  have hgen : Algebra.adjoin ℚ (Set.range v) = ⊤ := by
    rw [hrange]
    exact scaled_component_coefficients_generate_algebra g a ha
  have hint : ∀ j, IsIntegral ℤ (v j) := fun j =>
    actual_component_coefficientField_integral MonomialOrder.lex F hF g hg (e.symm j).val
  have hconj : ∀ (σ : L →ₐ[ℚ] ℂ) j, ‖σ (v j)‖ ≤ Real.exp (6*complexity P) := fun σ j =>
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
    change Fintype.card g.support ≤ (P.totalDegree+1)^2
    rw [Fintype.card_coe]
    exact H.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (primitiveFiber_totalDegree_le P hP) 1) 2)
  obtain ⟨w, hw, hint', hprim, hα⟩ := exists_small_integral_primitive_with_height L n v hgen hint
    (Real.exp (6*complexity P)) (Real.exp_pos _).le hconj
  refine ⟨∑ j, (w j : L)*v j, hint', hprim, ?_⟩
  intro σ
  exact (hα σ).trans (by
    have hr := primitive_component_degree_le P hY hi g hg
    have hn' : (n : ℝ) ≤ ((P.totalDegree : ℝ)+1)^2 := by exact_mod_cast hn
    have hr' : (Module.finrank ℚ L : ℝ) ≤ P.totalDegree := by exact_mod_cast hr
    gcongr)

/-- The explicit conjugate bound has logarithm at most twelve times the
original complexity. -/
theorem primitive_generator_height_log (d : ℕ) (M : ℝ) (hd : 1 ≤ d) (hM : 2 ≤ M)
    (hdM : (d : ℝ) ≤ M) :
    1 ≤ ((d : ℝ)+1)^2 * (d : ℝ)^2 * Real.exp (6*M) ∧
    Real.log (2 * (((d : ℝ)+1)^2 * (d : ℝ)^2 * Real.exp (6*M))) ≤ 12*M := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have he : 1 ≤ Real.exp (6*M) := Real.one_le_exp_iff.mpr (by linarith)
  constructor
  · have h1 : (1 : ℝ) ≤ ((d : ℝ)+1)^2 := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (d : ℝ)^2 := one_le_pow₀ hd1
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      mul_nonneg (sub_nonneg.mpr (show (1 : ℝ) ≤ ((d : ℝ)+1)^2*(d : ℝ)^2 by nlinarith)) (sub_nonneg.mpr he)]
  · rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (d : ℝ)+1 by positivity)
    have h0 := Real.log_le_sub_one_of_pos hd0
    norm_num at *
    nlinarith

/-- The actual integral minimal polynomial of a produced primitive element
has nonzero discriminant and the original quadratic-degree logarithmic budget. -/
theorem primitive_component_minpoly_discr_budget (P : Bivariate) (hY : 0 < yDegree P)
    (hi : Irreducible (genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    ∃ α : componentCoefficientField (k := ℚ) g, IsIntegral ℤ α ∧
      IntermediateField.adjoin ℚ {α} = ⊤ ∧ (minpoly ℤ α).discr ≠ 0 ∧
      Real.log |((minpoly ℤ α).discr : ℝ)| ≤ 24*(P.totalDegree : ℝ)^2*complexity P := by
  obtain ⟨α, hint, hprim, hconj⟩ := primitive_component_integral_generator P hY hi g hg
  have hdeg := original_degree_complexity P hY
  have hheight := primitive_generator_height_log P.totalDegree (complexity P) hdeg.1 hdeg.2.2 hdeg.2.1
  have H := integralPrimitive_minpoly_discr_budget (componentCoefficientField (k := ℚ) g)
    α hint hprim _ hheight.1 hconj
  refine ⟨α, hint, hprim, H.1, ?_⟩
  have hr : (Module.finrank ℚ (componentCoefficientField (k := ℚ) g) : ℝ) ≤ P.totalDegree := by
    exact_mod_cast primitive_component_degree_le P hY hi g hg
  calc
    _ ≤ 2*(Module.finrank ℚ (componentCoefficientField (k := ℚ) g) : ℝ)^2*(12*complexity P) :=
      H.2.trans (mul_le_mul_of_nonneg_left hheight.2 (by positivity))
    _ ≤ 2*(P.totalDegree : ℝ)^2*(12*complexity P) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith [hdeg.2.2])
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr 2) (by norm_num)
    _ = _ := by ring

end Hilbert326.Revised
