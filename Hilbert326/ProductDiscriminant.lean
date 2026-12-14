module

public import Hilbert326.IntegralDiscriminant

/-! Trace and discriminant of the actual finite product of number fields. -/

public noncomputable section

namespace Hilbert326.Revised

open Module Matrix

/-- Trace of a finite product algebra is the sum of the component traces. -/
theorem trace_pi_basis {η : Type*} [Fintype η] [DecidableEq η]
    {K : η → Type*} [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)]
    {ι : η → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (b : ∀ i, Basis (ι i) ℚ (K i)) (x : ∀ i, K i) :
    Algebra.trace ℚ (∀ i, K i) x = ∑ i, Algebra.trace ℚ (K i) (x i) := by
  rw [Algebra.trace_eq_matrix_trace (Pi.basis b), Matrix.trace, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Algebra.trace_eq_matrix_trace (b i), Matrix.trace]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, Pi.basis_repr, Pi.basis_apply]

/-- Determinant of a dependently indexed block diagonal matrix. -/
theorem det_blockDiagonal_dependent {η : Type*} [Fintype η] [DecidableEq η] [LinearOrder η]
    {ι : η → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (A : ∀ i, Matrix (ι i) (ι i) ℚ) :
    (Matrix.blockDiagonal' A).det = ∏ i, (A i).det := by
  have htri : (Matrix.blockDiagonal' A).BlockTriangular Sigma.fst := by
    intro i j hij
    simp only [Matrix.blockDiagonal'_apply, ne_of_gt hij, dite_false]
  rw [htri.det_fintype]
  apply Finset.prod_congr rfl
  intro k hk
  let e : ι k ≃ {i : Sigma ι // i.1 = k} := {
    toFun := fun j => ⟨⟨k,j⟩,rfl⟩
    invFun := fun i => i.2 ▸ i.1.2
    left_inv := by intro j; rfl
    right_inv := by rintro ⟨⟨i,j⟩,h⟩; change i = k at h; subst i; rfl }
  rw [← Matrix.det_reindex_self e.symm]
  congr 1
  ext i j
  simp [Matrix.reindex_apply, Matrix.toSquareBlock_def, Matrix.blockDiagonal', e]

/-- The product integral basis has the product of the component discriminants. -/
theorem discr_pi_basis {η : Type*} [Fintype η] [DecidableEq η] [LinearOrder η]
    {K : η → Type*} [∀ i, CommRing (K i)] [∀ i, Algebra ℚ (K i)]
    {ι : η → Type*} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    (b : ∀ i, Basis (ι i) ℚ (K i)) :
    Algebra.discr ℚ (Pi.basis b) = ∏ i, Algebra.discr ℚ (b i) := by
  have he : Algebra.traceMatrix ℚ (Pi.basis b) =
      Matrix.blockDiagonal' (fun i => Algebra.traceMatrix ℚ (b i)) := by
    ext ⟨i,a⟩ ⟨j,c⟩
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Pi.basis_apply,
      Matrix.blockDiagonal'_apply']
    by_cases hij : i=j
    · subst j
      rw [dif_pos rfl]
      rw [trace_pi_basis b]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k hk hki
        simp [Pi.single_eq_of_ne hki]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · rw [dif_neg hij, trace_pi_basis b]
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hik : i=k
      · subst k
        simp [Pi.mul_apply, Pi.single_apply, hij, Ne.symm hij]
      · simp [Pi.mul_apply, Pi.single_apply, hik, Ne.symm hik]
  rw [Algebra.discr_def, he, det_blockDiagonal_dependent]
  rfl

/-- For a product of number fields, any componentwise integral rational basis
has discriminant an integer square times the product of field discriminants. -/
theorem product_discr_eq_mul_square {η : Type*} [Fintype η] [DecidableEq η] [LinearOrder η]
    (K : η → Type*) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ (∀ i, K i))
    (hb : ∀ j i, IsIntegral ℤ (b j i)) :
    ∃ z : ℤ, z ≠ 0 ∧ Algebra.discr ℚ b =
      (z : ℚ)^2 * ∏ i, (NumberField.discr (K i) : ℚ) := by
  classical
  let e₀ := Pi.basis (fun i => NumberField.integralBasis (K i))
  let e := e₀.reindex (e₀.indexEquiv b)
  let A := e.toMatrix b
  have hint : ∀ i j, IsIntegral ℤ (A i j) := by
    intro i j
    change IsIntegral ℤ (e.repr (b j) i)
    dsimp only [e]
    rw [Basis.repr_reindex_apply]
    dsimp only [e₀]
    rw [Pi.basis_repr]
    exact integralBasis_repr_integral _ (hb j _) _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hint)
  have hunit : IsUnit A.det := e.isUnit_det b
  have hz0 : z ≠ 0 := by
    intro hzero
    have := hunit.ne_zero
    rw [← hz, hzero, map_zero] at this
    exact this rfl
  refine ⟨z, hz0, ?_⟩
  have he : Algebra.discr ℚ e = ∏ i, (NumberField.discr (K i) : ℚ) := by
    dsimp only [e]
    rw [Basis.coe_reindex, Algebra.discr_reindex]
    dsimp only [e₀]
    rw [discr_pi_basis]
    simp_rw [← NumberField.coe_discr]
  rw [← e.toMatrix_map_vecMul b, Algebra.discr_of_matrix_vecMul]
  change A.det ^ 2 * Algebra.discr ℚ e = _
  rw [← hz, he]
  rfl

/-- The product field discriminant is bounded by the trace discriminant of
any full integral rational lattice in the product. -/
theorem product_abs_discr_le {η : Type*} [Fintype η] [DecidableEq η] [LinearOrder η]
    (K : η → Type*) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ (∀ i, K i))
    (hb : ∀ j i, IsIntegral ℤ (b j i)) :
    ∏ i, |(NumberField.discr (K i) : ℚ)| ≤ |Algebra.discr ℚ b| := by
  obtain ⟨z, hz, he⟩ := product_discr_eq_mul_square K b hb
  rw [he, abs_mul, abs_pow, Finset.abs_prod]
  have hz1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast (Int.one_le_abs hz)
  have hz2 : (1 : ℚ) ≤ |(z : ℚ)|^2 := by nlinarith
  exact le_mul_of_one_le_left (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) hz2

end Hilbert326.Revised
