module

public import Hilbert326.BinaryFormIntegrality

/-! The triangular integral basis for a nonmonic binary form, with its exact
change-of-basis determinant. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial Finset

/-- The polynomial defining the jth triangular basis element, including 1 at j=0. -/
def binaryBasisPolynomial (f : ℤ[X]) (j : ℕ) : ℤ[X] :=
  if j = 0 then 1 else ∑ i ∈ range j, C (f.coeff (f.natDegree-j+1+i)) * X^(i+1)

/-- The integral coefficient change from the power basis to the triangular basis. -/
def binaryBasisMatrix (f : ℤ[X]) : Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ :=
  Matrix.of (fun i j => (binaryBasisPolynomial f j).coeff i)

theorem binaryBasisPolynomial_natDegree_le (f : ℤ[X]) (j : ℕ) :
    (binaryBasisPolynomial f j).natDegree ≤ j := by
  classical
  unfold binaryBasisPolynomial
  split_ifs with hj
  · simp
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.mp hi; omega)

theorem binaryBasisPolynomial_coeff_self (f : ℤ[X]) (j : ℕ) (hj : j ≤ f.natDegree) :
    (binaryBasisPolynomial f j).coeff j = if j=0 then 1 else f.leadingCoeff := by
  classical
  unfold binaryBasisPolynomial
  split_ifs with hz
  · subst j; simp
  · rw [finsetSum_coeff]
    rw [Finset.sum_eq_single (j-1)]
    · have h₁ : j-1+1=j := by omega
      have h₂ : f.natDegree-j+1+(j-1)=f.natDegree := by omega
      simp [coeff_C_mul_X_pow, h₁, h₂]
    · intro i hi hne
      have h₁ : i+1 ≠ j := by omega
      simp [coeff_C_mul_X_pow, h₁, Ne.symm h₁]
    · intro hnot
      exact (hnot (mem_range.mpr (by omega))).elim

theorem binaryBasisMatrix_det (f : ℤ[X]) (hf : 0 < f.natDegree) :
    (binaryBasisMatrix f).det = f.leadingCoeff ^ (f.natDegree-1) := by
  classical
  have htri : (binaryBasisMatrix f).IsUpperTriangular :=
    Matrix.matrixOfPolynomials_isUpperTriangular
      (fun j : Fin f.natDegree => binaryBasisPolynomial f j)
      (fun j => binaryBasisPolynomial_natDegree_le f j)
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag (j : Fin f.natDegree) : binaryBasisMatrix f j j =
      if j.val=0 then 1 else f.leadingCoeff := by
    exact binaryBasisPolynomial_coeff_self f j (Nat.le_of_lt j.isLt)
  simp_rw [hdiag]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
  generalize f.leadingCoeff = b
  rw [hn, Fin.prod_univ_succ]
  simp

theorem binaryBasisPolynomial_eval_integral {K : Type*} [Field K] (f : ℤ[X]) (θ : K)
    (hroot : f.eval₂ (Int.castRingHom K) θ=0) (j : ℕ) (hj : j ≤ f.natDegree) :
    IsIntegral ℤ ((binaryBasisPolynomial f j).eval₂ (Int.castRingHom K) θ) := by
  classical
  unfold binaryBasisPolynomial
  split_ifs with hz
  · rw [eval₂_one]; exact isIntegral_one
  · have h := binaryTail_isIntegral f θ hroot (f.natDegree-j+1) j (by omega) (by omega)
    simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    exact h

end Hilbert326.Revised
