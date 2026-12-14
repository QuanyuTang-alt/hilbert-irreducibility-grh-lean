module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Places

/-!
# Orders at a point whose local ring is a discrete valuation ring

Let `X` be an integral locally Noetherian scheme and `x` a point of codimension one whose local
ring `𝒪_{X,x}` is a discrete valuation ring. This file collects the facts about
`ord_x = AlgebraicGeometry.Scheme.ord · x` used to read the places of a curve that Mathlib does
not provide: two rational functions of the same order differ by a unit of `𝒪_{X,x}`. The other
facts used are Mathlib's: a rational function with `ord_x ≥ 0` comes from `𝒪_{X,x}`
(`AlgebraicGeometry.Scheme.exists_algebraMap_eq_iff_ord_nonneg`), elements of `𝒪_{X,x}` have
`ord_x ≥ 0` (`AlgebraicGeometry.Scheme.ord_algebraMap_nonneg`), elements of the maximal ideal
have `ord_x ≥ 1` (`AlgebraicGeometry.Scheme.mem_maximalIdeal_iff_one_le_ord`) and a uniformizer
has order one (`AlgebraicGeometry.Scheme.ord_algebraMap_irreducible`).

## Main results

* `Stacks.BombieriStepanov.exists_unit_mul_eq_of_ord_eq`
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace Stacks.BombieriStepanov

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {x : X} (hx : coheight x = 1)

include hx

/-- At a point of codimension one the order homomorphism of `X` is the valuation `Ring.ordFrac` of
the local ring `𝒪_{X,x}` on its fraction field. -/
theorem ordHom_eq_ordFrac :
    haveI : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
    X.ordHom x hx = Ring.ordFrac (X.presheaf.stalk x) := rfl

variable [IsDiscreteValuationRing (X.presheaf.stalk x)]

/-- Two nonzero rational functions of the same order differ by a unit of the local ring. -/
theorem exists_unit_mul_eq_of_ord_eq {f g : X.functionField} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : X.ord f x = X.ord g x) :
    ∃ u : (X.presheaf.stalk x)ˣ,
      algebraMap (X.presheaf.stalk x) X.functionField u * g = f := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le hx.le
  have hf' := (Scheme.ord_eq_iff hx hf).1 rfl
  have hg' := (Scheme.ord_eq_iff hx hg).1 h.symm
  rw [ordHom_eq_ordFrac hx] at hf' hg'
  obtain ⟨u, hu⟩ := Ring.associated_of_ordFrac_eq (R := X.presheaf.stalk x) g f
    (hg'.trans hf'.symm)
  exact ⟨u, by rw [← hu, Units.smul_def, Algebra.smul_def]⟩

end Stacks.BombieriStepanov

end
