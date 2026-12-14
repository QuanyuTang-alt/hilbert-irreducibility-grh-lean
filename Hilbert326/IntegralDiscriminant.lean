module

public import Hilbert326.FiberAlgebra

/-! The integral discriminant/index step for an actual number-field basis.
The basis elements need only be integral; their generator need not be. -/

public noncomputable section

namespace Hilbert326.Revised

open Module NumberField

/-- Coordinates of an integral element in the canonical integral basis are integers. -/
theorem integralBasis_repr_integral {K : Type*} [Field K] [NumberField K] (x : K)
    (hx : IsIntegral ℤ x) (i : Module.Free.ChooseBasisIndex ℤ (𝓞 K)) :
    IsIntegral ℤ ((integralBasis K).repr x i) := by
  let z : 𝓞 K := ⟨x, hx⟩
  have he : algebraMap (𝓞 K) K z = x := rfl
  rw [← he, integralBasis_repr_apply]
  exact isIntegral_algebraMap

/-- An integral rational basis has discriminant an integer square times the field
 discriminant. This proves the exact lattice determinant, not an assumed estimate. -/
theorem integralBasis_discr_eq_mul_square {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) :
    ∃ z : ℤ, z ≠ 0 ∧ Algebra.discr ℚ b = (z : ℚ)^2 * (NumberField.discr K : ℚ) := by
  classical
  let e := (integralBasis K).reindex ((integralBasis K).indexEquiv b)
  let A := e.toMatrix b
  have hint : ∀ i j, IsIntegral ℤ (A i j) := by
    intro i j
    change IsIntegral ℤ (e.repr (b j) i)
    dsimp only [e]
    rw [Basis.repr_reindex_apply]
    exact integralBasis_repr_integral (b j) (hb j) _
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hint)
  have hunit : IsUnit A.det := by
    exact e.isUnit_det b
  have hz0 : z ≠ 0 := by
    intro hzero
    have := hunit.ne_zero
    rw [← hz, hzero, map_zero] at this
    exact this rfl
  refine ⟨z, hz0, ?_⟩
  have he : Algebra.discr ℚ e = (NumberField.discr K : ℚ) := by
    dsimp only [e]
    rw [Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
  rw [← e.toMatrix_map_vecMul b, Algebra.discr_of_matrix_vecMul]
  change A.det ^ 2 * Algebra.discr ℚ e = _
  rw [← hz, he]
  rfl

/-- The absolute field discriminant is bounded by the discriminant of any integral
 rational basis. -/
theorem integralBasis_abs_discr_le {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (hb : ∀ i, IsIntegral ℤ (b i)) :
    |(NumberField.discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  obtain ⟨z, hz, he⟩ := integralBasis_discr_eq_mul_square b hb
  rw [he, abs_mul, abs_pow]
  have hz1 : (1 : ℚ) ≤ |(z : ℚ)| := by
    exact_mod_cast (Int.one_le_abs hz)
  have hz2 : (1 : ℚ) ≤ |(z : ℚ)|^2 := by nlinarith
  nlinarith [abs_nonneg (NumberField.discr K : ℚ)]

end Hilbert326.Revised
