module

public import Hilbert326.RuppertGoodReduction
public import Hilbert326.CompleteComponentImage
public import Hilbert326.ComponentLeadingReduction
public import Hilbert326.GeometricBadPrimes

/-! The integral certificate for an actual scaled component and the finite
bad-prime set of the primitive curve. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 MvPolynomial
open scoped NumberField MonomialOrder

theorem primitive_component_degree_product_le (P : Bivariate)
    (hY : 0 < yDegree P) (hi : Irreducible (genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    Module.finrank ℚ (componentCoefficientField (k := ℚ) g) * g.totalDegree ≤ P.totalDegree := by
  let F := primitiveFiber P
  let Q := MvPolynomial.map (Int.castRingHom ℚ) F
  have hir := primitiveFiber_irreducible_rat P hY hi
  have hmap : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) Q =
      MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F := by
    rw [MvPolynomial.map_map]
    congr 1
  have hgQ := hmap.symm ▸ hg
  have hQdeg : Q.totalDegree = F.totalDegree := by
    simp only [Q, MvPolynomial.totalDegree, support_map_of_injective F
      (f := Int.castRingHom ℚ) Int.cast_injective]
  rw [componentCoefficientField_finrank_eq_components MonomialOrder.lex Q hir g hgQ,
    component_count_mul_degree MonomialOrder.lex Q hir g hgQ, hQdeg]
  apply primitiveFiber_totalDegree_le P
  intro hz
  exact hi.ne_zero (by simp [genericFiber, hz])

/-- The actual scaled factor of the primitive curve has a certificate norm
of logarithmic size bounded by the original quadratic degree budget. -/
theorem primitive_component_noether_norm (P : Bivariate)
    (hY : 0 < yDegree P) (hi : Irreducible (genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    let F := primitiveFiber P
    let hF := (primitiveFiber_irreducible_int P hi).ne_zero
    let L := componentCoefficientField (k := ℚ) g
    let a := MonomialOrder.lex.leadingCoeff F
    ∃ N : ℤ, N ≠ 0 ∧ Real.log |(N : ℝ)| ≤ 30*(P.totalDegree : ℝ)^2*complexity P ∧
      ∀ (p : ℕ), ¬ (p : ℤ) ∣ N → ¬ (p : ℤ) ∣ a →
        ∀ (k : Type*) [Field k] [CharP k p], ∀ ρ : 𝓞 L →+* k,
          (actualComponentResiduePolynomial F hF g hg k ρ).totalDegree = g.totalDegree ∧
          Irreducible (actualComponentResiduePolynomial F hF g hg k ρ) := by
  intro F hF L a
  let E := AlgebraicClosure ℚ
  let q := coefficientFieldPolynomial (k := ℚ) g
  let hint := actual_component_coefficientField_integral MonomialOrder.lex F hF g hg
  let U := integralScaledPolynomial L q a hint
  let φ := (algebraMap L E).comp (algebraMap (𝓞 L) L)
  have ha := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hF
  have haE : (a : E) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hφ : Function.Injective φ :=
    (algebraMap L E).injective.comp NumberField.RingOfIntegers.coe_injective
  have heq : MvPolynomial.map φ U = MvPolynomial.C (a : E)*g := by
    rw [← MvPolynomial.map_map, integralScaledPolynomial_map, map_mul, MvPolynomial.map_C,
      map_intCast]
    exact congrArg ((MvPolynomial.C (a : E)) * ·) (coefficientFieldPolynomial_map (k := ℚ) g)
  have hu : IsUnit (MvPolynomial.C (a : E) : MvPolynomial (Fin 2) E) :=
    (isUnit_iff_ne_zero.mpr haE).map MvPolynomial.C
  have hI : Irreducible (MvPolynomial.map φ U) := by
    rw [heq, irreducible_mul_iff]
    exact .inr ⟨hg.1, hu⟩
  have hdegU : U.totalDegree = g.totalDegree := by
    have hdeg : (MvPolynomial.map φ U).totalDegree = U.totalDegree := by
      simp only [MvPolynomial.totalDegree, support_map_of_injective U hφ]
    rw [← hdeg, heq, totalDegree_mul_of_isDomain hu.ne_zero hg.1.ne_zero,
      totalDegree_C, zero_add]
  have hP : asY P ≠ 0 := by
    intro hz
    exact hi.ne_zero (by simp [genericFiber, hz])
  obtain ⟨_, hM, hM2⟩ := original_degree_complexity P hY
  have hepos := irreducible_component_totalDegree_pos g hg.1
  have hr := primitive_component_degree_product_le P hY hi g hg
  have he : g.totalDegree ≤ P.totalDegree :=
    (Nat.le_mul_of_pos_left _ (Module.finrank_pos : 0 < Module.finrank ℚ L)).trans hr
  have heM : (g.totalDegree : ℝ) ≤ complexity P := (by exact_mod_cast he : (g.totalDegree : ℝ) ≤ P.totalDegree).trans hM
  have hco (σ : L →ₐ[ℚ] ℂ) (s : Fin 2 →₀ ℕ) :
      ‖σ (algebraMap (𝓞 L) L (U.coeff s))‖ ≤ Real.exp (6*complexity P) := by
    rw [integralScaledPolynomial_coeff]
    exact primitive_factor_conjugate_height P hP g hg σ s
  obtain ⟨N, hN, hNb, hb⟩ := exists_ruppert_norm_certificate L E U g.totalDegree hepos hdegU
    hI (complexity P) (by linarith) heM hco
  have hdegBudget : (Module.finrank ℚ L : ℝ)*(g.totalDegree : ℝ)^2 ≤ (P.totalDegree : ℝ)^2 := by
    rw [pow_two, ← mul_assoc, pow_two]
    exact mul_le_mul (by exact_mod_cast hr) (by exact_mod_cast he)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨N, hN, hNb.trans ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hdegBudget
      (show 0 ≤ 30*complexity P by linarith)
    nlinarith only [h]
  · intro p hpN hpA k _ _ ρ
    have hak : (a : k) ≠ 0 := fun h => hpA ((CharP.intCast_eq_zero_iff k p a).mp h)
    obtain ⟨hd, hir⟩ := hb p hpN k ρ
    have hir' : Irreducible (MvPolynomial.map ρ U) := by
      have h := hir k
      change Irreducible (MvPolynomial.map (RingHom.id k) (MvPolynomial.map ρ U)) at h
      rwa [MvPolynomial.map_id] at h
    have hunit : IsUnit (MvPolynomial.C (a : k)⁻¹ : MvPolynomial (Fin 2) k) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hak)).map MvPolynomial.C
    change (MvPolynomial.C (a : k)⁻¹ * MvPolynomial.map ρ U).totalDegree = g.totalDegree ∧
      Irreducible (MvPolynomial.C (a : k)⁻¹ * MvPolynomial.map ρ U)
    refine ⟨?_, irreducible_mul_iff.mpr (.inr ⟨hir', hunit⟩)⟩
    rw [totalDegree_mul_of_isDomain hunit.ne_zero hir'.ne_zero, totalDegree_C, zero_add, hd]

private theorem primitive_leadingScalar_log_le (P : Bivariate) (hP : asY P ≠ 0)
    (hF : primitiveFiber P ≠ 0) :
    Real.log |((MonomialOrder.lex.leadingCoeff (primitiveFiber P) : ℤ) : ℝ)| ≤ 6*complexity P := by
  let F := primitiveFiber P
  let s := MonomialOrder.lex.degree F
  have hs : s ∈ F.support := MonomialOrder.lex.degree_mem_support hF
  have hn : F.coeff s ≠ 0 := mem_support_iff.mp hs
  have hh : (F.coeff s).natAbs ≤ height F := by
    unfold height
    exact Finset.le_sup (f := fun t : Fin 2 →₀ ℕ => (F.coeff t).natAbs) hs
  have hcast : |(F.coeff s : ℝ)| ≤ (height F : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast hh
  change Real.log |(F.coeff s : ℝ)| ≤ _
  have h0 : 0 < |(F.coeff s : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
  have h := (Real.log_le_log h0 (by linarith only [hcast, Nat.cast_nonneg (α := ℝ) (height F)])).trans
    (primitiveFiber_logHeight_le P hP)
  have hH : (1 : ℝ) ≤ height F := by exact_mod_cast height_pos F hF
  have hM : 0 ≤ complexity P := by
    linarith [primitiveFiber_logHeight_le P hP, Real.log_nonneg (show 1 ≤ 2*(height F : ℝ) by linarith)]
  linarith

/-- Outside a finite set of primes of bounded logarithmic weight the
primitive curve has the actual distinct irreducible residue components.
Its Frobenius-fixed count is the degree-one prime-ideal count of the
coefficient field. -/
theorem primitiveCurve_good_components (P : Bivariate) (hY : 0 < yDegree P)
    (hi : Irreducible (genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    let F := primitiveFiber P
    let K := componentCoefficientField (k := ℚ) g
    let a := MonomialOrder.lex.leadingCoeff F
    ∃ bad : Finset ℕ,
      (∀ p ∈ bad, p.Prime) ∧ (∑ p ∈ bad, Real.log (p : ℝ)) ≤ 64*(P.totalDegree : ℝ)^2*complexity P ∧
      ∀ (p : ℕ) (hp : p.Prime), p ∉ bad →
        P.totalDegree^2 < p ∧
        ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p],
          letI : DecidableEq k := Classical.decEq k
          (a : k) ≠ 0 ∧ ∃ S : Finset (MvPolynomial (Fin 2) k),
          (∀ h ∈ S, Irreducible h ∧ MonomialOrder.lex.Monic h ∧ h.totalDegree = g.totalDegree) ∧
          MvPolynomial.map (Int.castRingHom k) F = MvPolynomial.C (a : k)*∏ h ∈ S, h ∧
          (letI : Fact p.Prime := ⟨hp⟩;
            (S.filter (fun h => MvPolynomial.map (frobenius k p) h = h)).card =
              Hilbert326.degreeOneCount K p) := by
  classical
  intro F K a
  let hF := (primitiveFiber_irreducible_int P hi).ne_zero
  have hP : asY P ≠ 0 := by
    intro hz
    exact hi.ne_zero (by simp [genericFiber, hz])
  have ha := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hF
  have hlogA := primitive_leadingScalar_log_le P hP hF
  obtain ⟨α, _, _, hD, hlogD, himage⟩ := primitiveCurve_complete_residueImage P hY hi g hg
  obtain ⟨N, hN, hlogN, hcert⟩ := primitive_component_noether_norm P hY hi g hg
  obtain ⟨hd, _, hM⟩ := original_degree_complexity P hY
  let J : ℤ := a*(minpoly ℤ α).discr*N
  obtain ⟨hJ, hlogJ⟩ := geometric_product_log_budget a (minpoly ℤ α).discr N ha hD hN
    P.totalDegree (complexity P) 30 hd (by linarith) hlogA hlogD hlogN
  let bad := geometricBadPrimes P.totalDegree J
  refine ⟨bad, ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp' | hp'
    · exact Nat.prime_of_mem_primesLE hp'
    · exact (Nat.mem_primeFactors.mp hp').1
  · have H := geometricBadPrimes_logWeight_le P.totalDegree J hJ
    refine (H.trans (add_le_add_right hlogJ _)).trans ?_
    have hk := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)
    have h4 : Real.log 4 ≤ 4*complexity P := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg (P.totalDegree : ℝ))]
  · intro p hp hgood
    obtain ⟨hpD, hpJ⟩ := (not_mem_geometricBadPrimes P.totalDegree J hJ p hp).mp hgood
    refine ⟨hpD, ?_⟩
    intro k _ _ _
    letI : Fact p.Prime := ⟨hp⟩
    have hpAD : ¬ (p : ℤ) ∣ a*(minpoly ℤ α).discr := fun h => hpJ (dvd_mul_of_dvd_left h N)
    have hpA : ¬ (p : ℤ) ∣ a := fun h => hpAD (dvd_mul_of_dvd_left h _)
    have hpN : ¬ (p : ℤ) ∣ N := fun h => hpJ (dvd_mul_of_dvd_right h _)
    have hak : (a : k) ≠ 0 := fun h => hpA ((CharP.intCast_eq_zero_iff k p a).mp h)
    obtain ⟨S, hS, _, hprod, hfixed⟩ := himage p hp hpAD k
    refine ⟨hak, S, ?_, hprod, hfixed⟩
    intro f hf
    obtain ⟨ρ, rfl⟩ := (hS f).mp hf
    obtain ⟨hdeg, hir⟩ := hcert p hpN hpA k ρ
    exact ⟨hir, (actualComponentResiduePolynomial_monic F hF g hg p hp hpA k ρ).1, hdeg⟩

end Hilbert326.Revised
