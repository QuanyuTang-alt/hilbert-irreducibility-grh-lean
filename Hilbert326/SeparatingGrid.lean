module

public import Hilbert326.Statement

/-! The finite integer grid used to separate conjugate coefficient tuples in
Lemma `lem:components`. The separating weights are chosen within the prescribed
quadratic bound, not supplied as an additional premise. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Finset

/-- A finite family of nonzero linear forms can be avoided on an integer grid. -/
theorem exists_grid_avoiding_linearForms {ι : Type*} (n k : ℕ) (I : Finset ι)
    (L : ι → MvPolynomial (Fin n) ℂ) (hL : ∀ i ∈ I, L i ≠ 0)
    (hdeg : ∀ i ∈ I, (L i).totalDegree ≤ 1) (hcard : I.card ≤ k) :
    ∃ m : Fin n → ℕ, (∀ j, m j ≤ k) ∧
      ∀ i ∈ I, MvPolynomial.eval (fun j => (m j : ℂ)) (L i) ≠ 0 := by
  classical
  let f := ∏ i ∈ I, L i
  have hf : f ≠ 0 := Finset.prod_ne_zero_iff.mpr hL
  have hd : f.totalDegree ≤ k := by
    exact ((totalDegree_finsetProd I L).trans (by
      simpa using Finset.sum_le_sum hdeg)).trans hcard
  obtain ⟨a, ha, htop⟩ := Finset.exists_mem_eq_sup f.support
    (MvPolynomial.support_nonempty.mpr hf) (fun a => a.sum fun _ e => e)
  have hcoeff : f.coeff a ≠ 0 := MvPolynomial.mem_support_iff.mp ha
  have hatop : f.totalDegree = a.degree := by
    change f.support.sup (fun a => a.sum fun _ e => e) = a.sum (fun _ e => e)
    exact htop
  let S : Finset ℂ := (Finset.range (k+1)).image (fun j : ℕ => (j : ℂ))
  have hS : S.card = k+1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective]
    simp
  have haS (j : Fin n) : a j < S.card := by
    rw [hS]
    have haj : a j ≤ f.totalDegree :=
      (MvPolynomial.monomial_le_degreeOf j ha).trans (MvPolynomial.degreeOf_le_totalDegree f j)
    omega
  obtain ⟨z, hzS, hz⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    f a hcoeff hatop (fun _ => S) haS
  have hzNat (j : Fin n) : ∃ m : ℕ, m ≤ k ∧ (m : ℂ) = z j := by
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp (hzS j)
    exact ⟨m, by have := Finset.mem_range.mp hm; omega, he⟩
  choose m hm he using hzNat
  refine ⟨m, hm, ?_⟩
  intro i hi hzero
  apply hz
  have heq : (fun j => (m j : ℂ)) = z := funext he
  rw [← heq]
  change MvPolynomial.eval (fun j => (m j : ℂ)) (∏ i ∈ I, L i) = 0
  rw [MvPolynomial.eval_prod]
  exact Finset.prod_eq_zero hi hzero

/-- The linear combination corresponding to a coefficient vector. -/
def coefficientLinearForm {n : ℕ} (u : Fin n → ℂ) : MvPolynomial (Fin n) ℂ :=
  ∑ j : Fin n, MvPolynomial.C (u j) * MvPolynomial.X j

theorem coefficientLinearForm_eval {n : ℕ} (u z : Fin n → ℂ) :
    MvPolynomial.eval z (coefficientLinearForm u) = ∑ j : Fin n, u j * z j := by
  simp [coefficientLinearForm]

theorem coefficientLinearForm_totalDegree {n : ℕ} (u : Fin n → ℂ) :
    (coefficientLinearForm u).totalDegree ≤ 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem coefficientLinearForm_coeff {n : ℕ} (u : Fin n → ℂ) (j : Fin n) :
    (coefficientLinearForm u).coeff (Finsupp.single j 1) = u j := by
  classical
  simp [coefficientLinearForm, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X, Finsupp.single_left_inj (show (1 : ℕ) ≠ 0 by decide)]

/-- A nonzero coefficient vector gives a nonzero linear form. -/
theorem coefficientLinearForm_ne_zero {n : ℕ} {u : Fin n → ℂ} (hu : u ≠ 0) :
    coefficientLinearForm u ≠ 0 := by
  intro h
  apply hu
  funext j
  have he := congrArg (fun f : MvPolynomial (Fin n) ℂ => f.coeff (Finsupp.single j 1)) h
  simpa [coefficientLinearForm_coeff] using he

/-- Distinct coefficient tuples can be separated by one integer linear
combination with every weight at most `r²`. -/
theorem exists_separating_coefficient_weights (r n : ℕ) (u : Fin r → Fin n → ℂ)
    (hu : Function.Injective u) :
    ∃ m : Fin n → ℕ, (∀ j, m j ≤ r^2) ∧
      Function.Injective (fun i : Fin r => ∑ j : Fin n, u i j * (m j : ℂ)) := by
  classical
  let I : Finset (Fin r × Fin r) := Finset.univ.filter fun ij => ij.1 < ij.2
  let L (ij : Fin r × Fin r) := coefficientLinearForm (u ij.1 - u ij.2)
  have hL (ij : Fin r × Fin r) (hij : ij ∈ I) : L ij ≠ 0 := by
    apply coefficientLinearForm_ne_zero
    intro hzero
    have he : u ij.1 = u ij.2 := sub_eq_zero.mp hzero
    exact (Finset.mem_filter.mp hij).2.ne (hu he)
  have hdeg (ij : Fin r × Fin r) (_ : ij ∈ I) : (L ij).totalDegree ≤ 1 :=
    coefficientLinearForm_totalDegree _
  have hcard : I.card ≤ r^2 := by
    exact (Finset.card_filter_le _ _).trans (by simp [pow_two])
  obtain ⟨m, hm, havoid⟩ := exists_grid_avoiding_linearForms n (r^2) I L hL hdeg hcard
  have hne (a b : Fin r) (hab : a < b) :
      (∑ j : Fin n, u a j * (m j : ℂ)) ≠ ∑ j : Fin n, u b j * (m j : ℂ) := by
    intro he
    have h := havoid (a,b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩)
    apply h
    rw [coefficientLinearForm_eval]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  refine ⟨m, hm, ?_⟩
  intro a b he
  rcases lt_trichotomy a b with hab | heq | hba
  · exact (hne a b hab he).elim
  · exact heq
  · exact (hne b a hba he.symm).elim

/-- The same separator, with the manuscript's order of scalar multiplication. -/
theorem exists_separating_coefficient_weights_left (r n : ℕ) (u : Fin r → Fin n → ℂ)
    (hu : Function.Injective u) :
    ∃ m : Fin n → ℕ, (∀ j, m j ≤ r^2) ∧
      Function.Injective (fun i : Fin r => ∑ j : Fin n, (m j : ℂ) * u i j) := by
  simpa only [mul_comm] using exists_separating_coefficient_weights r n u hu

/-- For a genuine number field generated by integral coefficients, a primitive
integral element is obtained with integer weights bounded by the square of its
degree. Its primitivity is proved by separation of all complex embeddings. -/
theorem exists_small_integral_primitive (K : Type) [Field K] [NumberField K]
    (n : ℕ) (u : Fin n → K) (hu : Algebra.adjoin ℚ (Set.range u) = ⊤)
    (hint : ∀ j, IsIntegral ℤ (u j)) :
    ∃ m : Fin n → ℕ, (∀ j, m j ≤ (Module.finrank ℚ K)^2) ∧
      IsIntegral ℤ (∑ j : Fin n, (m j : K) * u j) ∧
      IntermediateField.adjoin ℚ {∑ j : Fin n, (m j : K) * u j} = ⊤ := by
  classical
  let r := Module.finrank ℚ K
  let e : (K →ₐ[ℚ] ℂ) ≃ Fin r := Fintype.equivFinOfCardEq (AlgHom.card ℚ K ℂ)
  let v (i : Fin r) (j : Fin n) : ℂ := e.symm i (u j)
  have hv : Function.Injective v := by
    intro a b hab
    apply e.symm.injective
    apply AlgHom.ext_of_adjoin_eq_top hu
    rintro x ⟨j, rfl⟩
    exact congrFun hab j
  obtain ⟨m, hm, hsep⟩ := exists_separating_coefficient_weights_left r n v hv
  let α : K := ∑ j : Fin n, (m j : K) * u j
  refine ⟨m, hm, ?_, ?_⟩
  · exact IsIntegral.sum _ (fun j _ => (isIntegral_natCast (R := ℤ) (m j)).mul (hint j))
  · change IntermediateField.adjoin ℚ {α} = ⊤
    apply (Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ
      (fun x => IsAlgClosed.splits _) α).mpr
    intro σ τ hστ
    have heval (σ : K →ₐ[ℚ] ℂ) : σ α =
        ∑ j : Fin n, (m j : ℂ) * v (e σ) j := by
      simp [α, v, map_sum, map_mul]
    apply e.injective
    apply hsep
    change (∑ j : Fin n, (m j : ℂ) * v (e σ) j) = ∑ j : Fin n, (m j : ℂ) * v (e τ) j
    rw [← heval, ← heval]
    exact hστ

/-- Every conjugate of an integer coefficient combination has the expected
explicit bound from the bounds on the individual conjugate coefficients. -/
theorem small_coefficient_combination_norm (K : Type) [Field K] [NumberField K]
    (n k : ℕ) (u : Fin n → K) (m : Fin n → ℕ) (hm : ∀ j, m j ≤ k)
    (H : ℝ) (hH : 0 ≤ H) (hu : ∀ (σ : K →ₐ[ℚ] ℂ) j, ‖σ (u j)‖ ≤ H)
    (σ : K →ₐ[ℚ] ℂ) :
    ‖σ (∑ j : Fin n, (m j : K) * u j)‖ ≤ (n : ℝ) * k * H := by
  rw [map_sum]
  calc
    _ ≤ ∑ j : Fin n, ‖σ ((m j : K) * u j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, (k : ℝ) * H := by
      apply Finset.sum_le_sum
      intro j _
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul (by exact_mod_cast hm j) (hu σ j) (norm_nonneg _) (Nat.cast_nonneg _)
    _ = _ := by simp [mul_assoc]

/-- The same chosen integral primitive element enjoys the simultaneous conjugate
bound from the manuscript's coefficient bound. -/
theorem exists_small_integral_primitive_with_height (K : Type) [Field K] [NumberField K]
    (n : ℕ) (u : Fin n → K) (hu : Algebra.adjoin ℚ (Set.range u) = ⊤)
    (hint : ∀ j, IsIntegral ℤ (u j)) (H : ℝ) (hH : 0 ≤ H)
    (hconj : ∀ (σ : K →ₐ[ℚ] ℂ) j, ‖σ (u j)‖ ≤ H) :
    ∃ m : Fin n → ℕ, (∀ j, m j ≤ (Module.finrank ℚ K)^2) ∧
      IsIntegral ℤ (∑ j : Fin n, (m j : K) * u j) ∧
      IntermediateField.adjoin ℚ {∑ j : Fin n, (m j : K) * u j} = ⊤ ∧
      ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (∑ j : Fin n, (m j : K) * u j)‖ ≤
        (n : ℝ) * (Module.finrank ℚ K : ℝ)^2 * H := by
  obtain ⟨m, hm, hint', hprim⟩ := exists_small_integral_primitive K n u hu hint
  refine ⟨m, hm, hint', hprim, ?_⟩
  intro σ
  exact_mod_cast small_coefficient_combination_norm K n ((Module.finrank ℚ K)^2) u m hm H hH hconj σ

end Hilbert326.Revised
