module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The exterior power of a linear equivalence

A linear equivalence `e : M ≃ₗ[R] N` induces a linear equivalence of exterior powers
`⋀ⁿ_R(M) ≃ₗ[R] ⋀ⁿ_R(N)`, with underlying map `exteriorPower.map n e` and inverse
`exteriorPower.map n e.symm`.

## Main definitions

* `exteriorPower.mapEquiv`: the exterior power of a linear equivalence.
-/

@[expose] public section

noncomputable section

namespace exteriorPower

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The exterior power of a linear equivalence. -/
def mapEquiv (e : M ≃ₗ[R] N) (n : ℕ) : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  LinearEquiv.ofLinearMap (map n e.toLinearMap) (map n e.symm.toLinearMap)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

/-- `exteriorPower.mapEquiv e n` acts as `exteriorPower.map n e`. -/
@[simp]
theorem mapEquiv_apply (e : M ≃ₗ[R] N) (n : ℕ) (x : ↥(⋀[R]^n M)) :
    mapEquiv e n x = map n e.toLinearMap x := rfl

/-- The inverse of `exteriorPower.mapEquiv e n` acts as `exteriorPower.map n e.symm`. -/
@[simp]
theorem mapEquiv_symm_apply (e : M ≃ₗ[R] N) (n : ℕ) (y : ↥(⋀[R]^n N)) :
    (mapEquiv e n).symm y = map n e.symm.toLinearMap y := rfl

end exteriorPower
