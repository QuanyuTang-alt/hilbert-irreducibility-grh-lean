module

public import Hilbert326.BinaryBasisDet

/-! The actual rational basis after an invertible triangular change, for the
quotient by a nonmonic polynomial. No integrality of the root is assumed. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial

theorem natDegree_intMap (f : ℤ[X]) :
    (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
  natDegree_map_eq_of_injective Int.cast_injective f

/-- Rational power basis on the finite separable algebra presentation. -/
def rationalPowerBasis (f : ℤ[X]) (hf : f ≠ 0) :
    Module.Basis (Fin f.natDegree) ℚ (AdjoinRoot (f.map (Int.castRingHom ℚ))) :=
  (AdjoinRoot.powerBasis (Polynomial.map_ne_zero_iff Int.cast_injective |>.mpr hf)).basis.reindex
    (finCongr (natDegree_intMap f))

/-- The triangular change over ℚ is invertible without requiring that f is monic. -/
theorem binaryBasisMatrix_rational_unit (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) :
    IsUnit ((Int.castRingHom ℚ).mapMatrix (binaryBasisMatrix f)).det := by
  rw [← RingHom.map_det, binaryBasisMatrix_det f hn]
  apply isUnit_iff_ne_zero.mpr
  change ((f.leadingCoeff ^ (f.natDegree-1) : ℤ) : ℚ) ≠ 0
  exact_mod_cast (pow_ne_zero (f.natDegree-1) (leadingCoeff_ne_zero.mpr hf))

/-- The actual rational triangular basis. -/
def rationalBinaryBasis (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) :
    Module.Basis (Fin f.natDegree) ℚ (AdjoinRoot (f.map (Int.castRingHom ℚ))) :=
  (rationalPowerBasis f hf).map
    (Matrix.toLinearEquiv (rationalPowerBasis f hf)
      ((Int.castRingHom ℚ).mapMatrix (binaryBasisMatrix f))
      (binaryBasisMatrix_rational_unit f hf hn))

/-- Formula exhibiting the columns of the integral matrix in the rational basis. -/
theorem rationalBinaryBasis_apply (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree)
    (j : Fin f.natDegree) :
    rationalBinaryBasis f hf hn j = ∑ i : Fin f.natDegree,
      ((binaryBasisPolynomial f j).coeff i : ℚ) • rationalPowerBasis f hf i := by
  rw [rationalBinaryBasis, Module.Basis.map_apply, Matrix.toLinearEquiv_apply, Matrix.toLin_self]
  rfl

/-- The reindexed power basis consists of the actual powers of the quotient root. -/
theorem rationalPowerBasis_apply (f : ℤ[X]) (hf : f ≠ 0) (j : Fin f.natDegree) :
    rationalPowerBasis f hf j = AdjoinRoot.root (f.map (Int.castRingHom ℚ)) ^ (j : ℕ) := by
  simp only [rationalPowerBasis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis_gen]
  rfl

/-- The basis columns are the evaluations of the original integral binary-form polynomials. -/
theorem rationalBinaryBasis_eval (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree)
    (j : Fin f.natDegree) :
    rationalBinaryBasis f hf hn j = (binaryBasisPolynomial f j).eval₂
      (Int.castRingHom _) (AdjoinRoot.root (f.map (Int.castRingHom ℚ))) := by
  rw [rationalBinaryBasis_apply]
  simp_rw [rationalPowerBasis_apply, Algebra.smul_def]
  have hdeg : (binaryBasisPolynomial f j).natDegree < f.natDegree :=
    (binaryBasisPolynomial_natDegree_le f j).trans_lt j.isLt
  rw [eval₂_eq_sum_range' (Int.castRingHom (AdjoinRoot (f.map (Int.castRingHom ℚ)))) hdeg,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1

/-- Exact discriminant scaling under the actual integral triangular change of basis. -/
theorem rationalBinaryBasis_discr (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree) :
    Algebra.discr ℚ (rationalBinaryBasis f hf hn) =
      ((f.leadingCoeff : ℚ) ^ (f.natDegree-1)) ^ 2 *
        Algebra.discr ℚ (rationalPowerBasis f hf) := by
  let A := (Int.castRingHom ℚ).mapMatrix (binaryBasisMatrix f)
  have he : (rationalBinaryBasis f hf hn : Fin f.natDegree → _) =
      Matrix.vecMul (rationalPowerBasis f hf) (A.map (algebraMap ℚ _)) := by
    funext j
    rw [rationalBinaryBasis_apply]
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Algebra.smul_def]
    apply Finset.sum_congr rfl
    intro i hi
    change _ * _ = _ * _
    rw [mul_comm]
    rfl
  rw [he, Algebra.discr_of_matrix_vecMul]
  have hd : A.det = (f.leadingCoeff : ℚ) ^ (f.natDegree-1) := by
    dsimp [A]
    rw [← RingHom.map_det, binaryBasisMatrix_det f hn, map_pow]
    rfl
  rw [hd]

end Hilbert326.Revised
