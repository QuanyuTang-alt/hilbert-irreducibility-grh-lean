module

public import Hilbert326.BinaryBasis

/-! Compute the trace discriminant of the power basis by evaluating at its
 distinct roots, without assuming that the original quotient is a field. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial Module Matrix

/-- If evaluation of a basis under a family of algebra homomorphisms gives
an invertible square matrix, the trace of multiplication is the sum of the evaluations. -/
theorem trace_eq_sum_evaluations {A E : Type*} [CommRing A] [Algebra ℚ A]
    [Field E] [Algebra ℚ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ A) (σ : ι → A →ₐ[ℚ] E)
    (hV : IsUnit (Matrix.of (fun i j => σ i (b j))).det) (x : A) :
    algebraMap ℚ E (Algebra.trace ℚ A x) = ∑ i, σ i x := by
  let V : Matrix ι ι E := Matrix.of (fun i j => σ i (b j))
  let L := (Algebra.leftMulMatrix b x).map (algebraMap ℚ E)
  let D := Matrix.diagonal (fun i => σ i x)
  have hVL : V * L = D * V := by
    ext i j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, L, D, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
    have he := congrArg (σ i) (b.sum_repr (x * b j))
    simpa only [map_sum, map_smul, Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm] using he
  have hL : L = V⁻¹ * D * V := by
    rw [Matrix.mul_assoc, ← hVL, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul V hV, Matrix.one_mul]
  rw [Algebra.trace_eq_matrix_trace b, AddMonoidHom.map_trace]
  change L.trace = _
  rw [hL, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv V hV, Matrix.one_mul, Matrix.trace_diagonal]

/-- The power-basis trace discriminant is the square of the Vandermonde
determinant for any enumeration of the distinct roots of the polynomial. -/
theorem rationalPowerBasis_discr_vandermonde {E : Type*} [Field E] [Algebra ℚ E]
    (f : ℤ[X]) (hf : f ≠ 0) (v : Fin f.natDegree → E) (hv : Function.Injective v)
    (hroot : ∀ i, (f.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ E) (v i) = 0) :
    algebraMap ℚ E (Algebra.discr ℚ (rationalPowerBasis f hf)) = (Matrix.vandermonde v).det ^ 2 := by
  let g := f.map (Int.castRingHom ℚ)
  let b := rationalPowerBasis f hf
  let σ (i : Fin f.natDegree) : AdjoinRoot g →ₐ[ℚ] E :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId ℚ E) (v i) (hroot i)
  have hvb (i j : Fin f.natDegree) : σ i (b j) = Matrix.vandermonde v i j := by
    dsimp only [b]
    rw [rationalPowerBasis_apply, map_pow, Matrix.vandermonde_apply]
    congr 1
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hV : Matrix.of (fun i j => σ i (b j)) = Matrix.vandermonde v :=
    Matrix.ext hvb
  have hU : IsUnit (Matrix.of (fun i j => σ i (b j))).det := by
    rw [hV, isUnit_iff_ne_zero]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hv
  have hG : (Algebra.traceMatrix ℚ b).map (algebraMap ℚ E) =
      (Matrix.vandermonde v).transpose * Matrix.vandermonde v := by
    ext i j
    simp only [Matrix.map_apply, Algebra.traceMatrix_apply, Algebra.traceForm_apply,
      trace_eq_sum_evaluations b σ hU, map_mul, hvb, Matrix.mul_apply, Matrix.transpose_apply]
  change algebraMap ℚ E (Algebra.discr ℚ b) = _
  rw [Algebra.discr_def, RingHom.map_det, RingHom.mapMatrix_apply, hG,
    Matrix.det_mul, Matrix.det_transpose, pow_two]

end Hilbert326.Revised
