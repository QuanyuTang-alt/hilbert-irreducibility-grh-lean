module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import StacksCore.Tactic.StacksAttribute

/-! # Basic constructions about subalgebras -/

@[expose] public section

/-- Users need to provide their own simp lemmas for `algebraMap` and `SMul`. -/
@[reducible] def Algebra.ofMapLE
    {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {R' : Subsemiring R} {S' : Subsemiring S} (h : R'.map (algebraMap R S) ≤ S') :
    Algebra R' S' := Subalgebra.algebra (R := R') <|
  { __ := S'
    algebraMap_mem' r := h ⟨r, r.property, rfl⟩ }

/-- The algebra structure `Algebra.ofMapLE h` of `S'` over `R'` is compatible with the actions of
`R'` and `S'` on `S`. -/
theorem IsScalarTower.ofMapLE {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    {R' : Subsemiring R} {S' : Subsemiring S} (h : R'.map (algebraMap R S) ≤ S') :
    letI := Algebra.ofMapLE h
    IsScalarTower R' S' S :=
  letI := Algebra.ofMapLE h
  ⟨fun x y z ↦ smul_assoc x.val y.val z⟩

add_to_stacks 074A Subalgebra.algebra
add_to_stacks 074A Subalgebra.isScalarTower_mid
