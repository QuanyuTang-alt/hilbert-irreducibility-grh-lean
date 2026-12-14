module

public import Hilbert326.SeparatingGrid
public import Hilbert326.IntegralDiscriminant
public import Hilbert326.PolynomialDiscriminant

/-! A discriminant bound for the actual integral primitive element chosen in the
coefficient field. No normal closure enters the bound. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Finset NumberField Polynomial Module

/-- The power-basis discriminant has quadratic degree dependence in the
logarithmic conjugate bound. -/
theorem integralPrimitive_powerBasis_log_discr_le (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (H : ℝ) (hH : 1 ≤ H) (hconj : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ H) :
    Real.log |(Algebra.discr ℚ
      (PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ α) hprim).basis : ℚ)| ≤
      2 * (Module.finrank ℚ K : ℝ)^2 * Real.log (2*H) := by
  classical
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ α) hprim
  have hgen : pb.gen = α := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hb (i : Fin pb.dim) : IsIntegral ℤ (pb.basis i) := by
    rw [pb.basis_eq_pow, hgen]
    exact hint.pow _
  have hfield : |(NumberField.discr K : ℝ)| ≤ |(Algebra.discr ℚ pb.basis : ℚ)| := by
    exact_mod_cast integralBasis_abs_discr_le pb.basis hb
  let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank])
  have hp := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  have hprod : |(Algebra.discr ℚ pb.basis : ℚ)| =
      ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, ‖e j α - e i α‖ ^ 2 := by
    have h := congrArg norm hp
    simpa only [eq_ratCast, Complex.norm_ratCast, Rat.cast_abs, hgen, norm_prod, norm_pow] using h
  have hdiff (i j : Fin pb.dim) : ‖e j α - e i α‖ ≤ 2*H := by
    exact (norm_sub_le _ _).trans (by linarith [hconj (e j), hconj (e i)])
  have hpower : (∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, ‖e j α - e i α‖ ^ 2) ≤
      (2*H) ^ (2 * pb.dim^2) := by
    have hbase : 1 ≤ (2*H)^2 := by nlinarith
    calc
      _ ≤ ∏ i : Fin pb.dim, (2*H) ^ (2 * pb.dim) := by
        apply Finset.prod_le_prod₀
        · intro i _; positivity
        · intro i _
          calc
            _ ≤ ∏ _j ∈ Finset.Ioi i, (2*H)^2 := by
              apply Finset.prod_le_prod₀
              · intro j _; positivity
              · intro j _; exact pow_le_pow_left₀ (norm_nonneg _) (hdiff i j) 2
            _ ≤ ∏ _j : Fin pb.dim, (2*H)^2 := by
              exact Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
                (fun j _ => by positivity) (fun j _ _ => hbase)
            _ = _ := by simp [pow_mul, Nat.mul_comm]
      _ = (2*H) ^ (2 * pb.dim^2) := by simp [← pow_mul]; congr 1 <;> ring
  have hDpos : (0 : ℝ) < |((Algebra.discr ℚ pb.basis : ℚ) : ℝ)| := by
    apply abs_pos.mpr
    exact_mod_cast Algebra.discr_not_zero_of_basis ℚ pb.basis
  have hbound := hprod ▸ hpower
  rw [← Rat.cast_abs] at hDpos
  have hlog := Real.log_le_log hDpos hbound
  rw [Real.log_pow] at hlog
  have hdim : pb.dim = Module.finrank ℚ K := pb.finrank.symm
  conv at hlog => rhs; rw [hdim]
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Rat.cast_abs] using hlog

/-- The actual field discriminant is no larger than the integral power-basis
discriminant, hence satisfies the same quadratic logarithmic bound. -/
theorem integralPrimitive_log_discr_le (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (H : ℝ) (hH : 1 ≤ H) (hconj : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ H) :
    Real.log |(NumberField.discr K : ℝ)| ≤
      2 * (Module.finrank ℚ K : ℝ)^2 * Real.log (2*H) := by
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ α) hprim
  have hb (i : Fin pb.dim) : IsIntegral ℤ (pb.basis i) := by
    rw [pb.basis_eq_pow, PowerBasis.ofAdjoinSimpleEqTop_gen]
    exact hint.pow _
  have hfield : |(NumberField.discr K : ℝ)| ≤ |(Algebra.discr ℚ pb.basis : ℚ)| := by
    exact_mod_cast integralBasis_abs_discr_le pb.basis hb
  have hDpos : 0 < |(NumberField.discr K : ℝ)| := abs_pos.mpr (by
    exact_mod_cast NumberField.discr_ne_zero K)
  rw [Rat.cast_abs] at hfield
  exact (Real.log_le_log hDpos hfield).trans
    (integralPrimitive_powerBasis_log_discr_le K α hint hprim H hH hconj)

/-- For the actual coefficient field, the bounded integral primitive element
produces a quadratic discriminant budget in the individual coefficient height. -/
theorem coefficientField_log_discr_le (K : Type) [Field K] [NumberField K]
    (n : ℕ) (u : Fin n → K) (hu : Algebra.adjoin ℚ (Set.range u) = ⊤)
    (hint : ∀ j, IsIntegral ℤ (u j)) (H : ℝ) (hH : 0 ≤ H)
    (hconj : ∀ (σ : K →ₐ[ℚ] ℂ) j, ‖σ (u j)‖ ≤ H) :
    Real.log |(NumberField.discr K : ℝ)| ≤
      2 * (Module.finrank ℚ K : ℝ)^2 *
        Real.log (2 * max 1 ((n : ℝ) * (Module.finrank ℚ K : ℝ)^2 * H)) := by
  obtain ⟨m, hm, hint', hprim, hheight⟩ :=
    exists_small_integral_primitive_with_height K n u hu hint H hH hconj
  apply integralPrimitive_log_discr_le K _ hint' hprim _ (le_max_left _ _)
  intro σ
  exact (hheight σ).trans (le_max_right _ _)

/-- Compress the coefficient-field discriminant estimate to the manuscript's
quadratic degree/log-height scale. The coefficient bounds still have to be
produced for the actual absolute factor. -/
theorem coefficientField_discr_quadratic_budget (K : Type) [Field K] [NumberField K]
    (n d : ℕ) (u : Fin n → K) (hu : Algebra.adjoin ℚ (Set.range u) = ⊤)
    (hint : ∀ j, IsIntegral ℤ (u j)) (M c : ℝ) (hM : 2 ≤ M) (hc : 0 ≤ c)
    (hd : 1 ≤ d) (hdM : (d : ℝ) ≤ M) (hn : n ≤ (d+1)^2)
    (hr : Module.finrank ℚ K ≤ d)
    (hconj : ∀ (σ : K →ₐ[ℚ] ℂ) j, ‖σ (u j)‖ ≤ Real.exp (c*M)) :
    Real.log |(NumberField.discr K : ℝ)| ≤
      2 * (c+6) * (d : ℝ)^2 * M := by
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hMpos : 0 < M := by linarith
  have hcm : 0 ≤ c*M := mul_nonneg hc hMpos.le
  have he : 1 ≤ Real.exp (c*M) := Real.one_le_exp_iff.mpr hcm
  have hr0 : 0 ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hr' : (Module.finrank ℚ K : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr
  have hn' : (n : ℝ) ≤ ((d : ℝ)+1)^2 := by exact_mod_cast hn
  let A : ℝ := ((d : ℝ)+1)^2 * (d : ℝ)^2 * Real.exp (c*M)
  have hA : 1 ≤ A := by
    dsimp [A]
    have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hsq1 : (1 : ℝ) ≤ ((d : ℝ)+1)^2 := one_le_pow₀ (by linarith)
    have hsq2 : (1 : ℝ) ≤ (d : ℝ)^2 := one_le_pow₀ hd1
    have hp : (1 : ℝ) ≤ ((d : ℝ)+1)^2 * (d : ℝ)^2 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr he)]
  have hprod : (n : ℝ) * (Module.finrank ℚ K : ℝ)^2 * Real.exp (c*M) ≤ A := by
    dsimp [A]
    gcongr
  have hmax : max 1 ((n : ℝ)*(Module.finrank ℚ K : ℝ)^2 * Real.exp (c*M)) ≤ A :=
    max_le hA hprod
  have hlog : Real.log (2 * max 1 ((n : ℝ)*(Module.finrank ℚ K : ℝ)^2 * Real.exp (c*M))) ≤
      (c+6)*M := by
    calc
      _ ≤ Real.log (2*A) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + 2*Real.log ((d : ℝ)+1) + 2*Real.log (d : ℝ) + c*M := by
        dsimp [A]
        rw [Real.log_mul (by norm_num) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
        ring
      _ ≤ _ := by
        have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        have h1 := Real.log_le_sub_one_of_pos (show 0 < (d : ℝ)+1 by positivity)
        have h0 := Real.log_le_sub_one_of_pos hdpos
        nlinarith
  have h := coefficientField_log_discr_le K n u hu hint (Real.exp (c*M)) (Real.exp_pos _).le hconj
  have hb : 0 ≤ (c+6)*M := by positivity
  have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*(Module.finrank ℚ K : ℝ)^2)
  have hdeg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hr' 2) (by norm_num : (0 : ℝ) ≤ 2)) hb
  nlinarith

/-- The integral minimal polynomial of a primitive integral element has the
same absolute discriminant as its actual rational power basis. -/
theorem integralPrimitive_minpoly_abs_discr_eq (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤) :
    |((minpoly ℤ α).discr : ℝ)| =
      |(Algebra.discr ℚ (PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ α) hprim).basis : ℚ)| := by
  classical
  let f := minpoly ℤ α
  let pb : PowerBasis ℚ K := PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ α) hprim
  have hgen : pb.gen = α := PowerBasis.ofAdjoinSimpleEqTop_gen _ _
  have hm : f.Monic := minpoly.monic hint
  have hmap : f.map (Int.castRingHom ℚ) = minpoly ℚ α := by
    exact (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint).symm
  let g := f.map (Int.castRingHom ℂ)
  have hmaps : (minpoly ℚ α).map (algebraMap ℚ ℂ) = g := by
    rw [← hmap, Polynomial.map_map]
    exact congrArg (fun φ : ℤ →+* ℂ => f.map φ) (Subsingleton.elim _ _)
  have hd : g.natDegree = pb.dim := by
    rw [← hmaps, natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective,
      ← hgen, pb.natDegree_minpoly]
  have hn : 0 < pb.dim := pb.finrank ▸ Module.finrank_pos
  have hsep : (minpoly ℚ α).Separable := Algebra.IsSeparable.isSeparable ℚ α
  have hg : g.Separable := hmaps ▸ hsep.map
  let e : Fin pb.dim ≃ (K →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank])
  have hinj : Function.Injective (fun i : Fin pb.dim => e i α) := by
    intro i j h
    apply e.injective
    exact (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
      (fun _ => IsAlgClosed.splits _) α).mp hprim h
  let v : Fin pb.dim ↪ ℂ := ⟨fun i => e i α, hinj⟩
  have hvroot (i : Fin pb.dim) : v i ∈ g.roots := by
    apply (Polynomial.mem_roots hg.ne_zero).mpr
    rw [← hmaps]
    change ((minpoly ℚ α).map (algebraMap ℚ ℂ)).eval (v i) = 0
    rw [Polynomial.eval_map_algebraMap]
    change Polynomial.aeval (e i α) (minpoly ℚ α) = 0
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hr : (Finset.univ : Finset (Fin pb.dim)).val.map v = g.roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset ((Multiset.nodup_map_iff_of_injective v.injective).mpr (Finset.univ.nodup))).mpr
      intro z hz
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
      exact hvroot i
    · rw [← (IsAlgClosed.splits g).natDegree_eq_card_roots, hd]
      simp
  have hP := polynomial_discr_norm_vandermonde g hn hd v hr
  have hB := Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e
  have hnorm := congrArg norm hB
  have hV : ‖(Matrix.vandermonde v).det‖^2 =
      ∏ i : Fin pb.dim, ∏ j ∈ Finset.Ioi i, ‖e j α - e i α‖^2 := by
    rw [Matrix.det_vandermonde, norm_prod, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [norm_prod, ← Finset.prod_pow]
    rfl
  rw [hV] at hP
  have hD : g.discr = (f.discr : ℂ) := polynomial_discr_map_injective
    (Int.castRingHom ℂ) Int.cast_injective f (by
      have hdf : g.natDegree = f.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
      rw [← hdf, hd]; exact hn)
  have hL : g.leadingCoeff = 1 := (hm.map _).leadingCoeff
  rw [hD, hL, norm_one, one_pow, one_mul] at hP
  simp only [eq_ratCast, Complex.norm_ratCast, Rat.cast_abs, hgen, norm_prod, norm_pow] at hnorm
  simpa only [Complex.norm_intCast, Rat.cast_abs] using hP.trans hnorm.symm

/-- The nonzero discriminant of the actual integral minimal polynomial has the
quadratic degree bound needed in the bad-prime integer. -/
theorem integralPrimitive_minpoly_discr_budget (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (H : ℝ) (hH : 1 ≤ H) (hconj : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ H) :
    (minpoly ℤ α).discr ≠ 0 ∧
      Real.log |((minpoly ℤ α).discr : ℝ)| ≤
        2 * (Module.finrank ℚ K : ℝ)^2 * Real.log (2*H) := by
  have he := integralPrimitive_minpoly_abs_discr_eq K α hint hprim
  refine ⟨?_, ?_⟩
  · intro hz
    rw [hz, Int.cast_zero, abs_zero] at he
    exact (Algebra.discr_not_zero_of_basis ℚ
      (PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ α) hprim).basis)
      (by
        have hq : |Algebra.discr ℚ
          (PowerBasis.ofAdjoinSimpleEqTop (IsIntegral.of_finite ℚ α) hprim).basis| = (0 : ℚ) := by
          exact_mod_cast he.symm
        exact abs_eq_zero.mp hq)
  · rw [he, Rat.cast_abs]
    exact integralPrimitive_powerBasis_log_discr_le K α hint hprim H hH hconj

end Hilbert326.Revised
