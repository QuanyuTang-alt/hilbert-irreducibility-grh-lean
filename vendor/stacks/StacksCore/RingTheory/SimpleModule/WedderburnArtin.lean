module

public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleRing.Matrix
public import StacksCore.Data.Matrix.Composition
public import StacksCore.RingTheory.Finiteness.Basic
public import StacksCore.RingTheory.Morita.End
import StacksCore.Tactic.StacksAttribute

/-!
# Wedderburn-Artin theorem for artinian simple rings
-/

add_to_stacks 0747 IsSimpleRing.exists_algEquiv_matrix_divisionRing
add_to_stacks 074E "(1), uniqueness" IsSimpleRing.nonempty_linearEquiv_of_isSimpleModule

@[expose] public section

namespace IsSimpleRing

universe u v w

variable (k : Type u) (A : Type v) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]

@[stacks 074K "part (ii) and (iii)"]
theorem wedderburn_artin_divisionring_unique {n n' : ℕ} [NeZero n] [NeZero n']
    {D : Type w} [DivisionRing D] [Algebra k D] {D' : Type w} [DivisionRing D'] [Algebra k D']
    (wdb : A ≃ₐ[k] Matrix (Fin n) (Fin n) D) (wdb' : A ≃ₐ[k] Matrix (Fin n') (Fin n') D') :
    Nonempty (D ≃ₐ[k] D') := by
  have : IsSimpleRing A := .of_ringEquiv wdb.symm.toRingEquiv inferInstance
  let _ : Module A (Fin n → D) := Module.compHom _ wdb.toRingEquiv.toRingHom
  have : IsScalarTower k A (Fin n → D) :=
    IsSimpleRing.isScalarTower_compHom_pi k A D wdb
  have : IsSimpleModule A (Fin n → D) := simple_mod_of_wedderburn k A D wdb
  obtain ⟨iso⟩ := end_simple_mod_of_wedderburn' k A n D wdb (Fin n → D)
  obtain ⟨iso'⟩ := end_simple_mod_of_wedderburn' k A n' D' wdb' (Fin n → D)
  exact ⟨AlgEquiv.op.symm (iso.symm.trans iso')⟩

theorem wedderburn_artin_size_unique {n n' : ℕ} [NeZero n] [NeZero n']
    {D : Type w} [DivisionRing D] [Algebra k D] {D' : Type w} [DivisionRing D'] [Algebra k D']
    (wdb : A ≃ₐ[k] Matrix (Fin n) (Fin n) D) (wdb' : A ≃ₐ[k] Matrix (Fin n') (Fin n') D') :
    n = n' := by
  obtain ⟨iso⟩ := wedderburn_artin_divisionring_unique k A wdb wdb'
  have inst1 : Module.Finite k (Matrix (Fin n) (Fin n) D) :=
    Module.Finite.of_injective _ wdb.toLinearEquiv.symm.injective
  let e : Matrix (Fin n) (Fin n) D ≃ₐ[k] Matrix (Fin n') (Fin n') D :=
    wdb.symm.trans (wdb'.trans iso.symm.mapMatrix)
  have : Module.Finite k D := Module.finite_of_matrix (Fin n) (Fin n)
  have : 0 ≠ Module.finrank k D := ne_of_lt <| Module.finrank_pos
  have eq3 : n * n * Module.finrank k D = n' * n' * Module.finrank k D := by
    convert e.toLinearEquiv.finrank_eq <;> simp [Module.finrank_matrix]
  simpa [this.symm,  Nat.mul_self_inj] using eq3

/-- Two finite-dimensional simple algebras whose matrix algebras are isomorphic are matrix
algebras over a common division algebra. Note that finite-dimensionality of `B` follows
from the isomorphism, and no centrality is assumed. -/
theorem wedderburn_artin_common_divisionring {n m : ℕ} [NeZero n] [NeZero m]
    {B : Type v} [Ring B] [Algebra k B] [IsSimpleRing A] [IsSimpleRing B]
    (e : Matrix (Fin n) (Fin n) A ≃ₐ[k] Matrix (Fin m) (Fin m) B) :
    ∃ (D : Type v) (_ : DivisionRing D) (_ : Algebra k D) (p q : ℕ) (_ : NeZero p) (_ : NeZero q),
      Nonempty (A ≃ₐ[k] Matrix (Fin p) (Fin p) D) ∧
        Nonempty (B ≃ₐ[k] Matrix (Fin q) (Fin q) D) := by
  have : IsArtinianRing A := .of_finite k A
  have : Module.Finite k (Matrix (Fin m) (Fin m) B) := .equiv e.toLinearEquiv
  have : Module.Finite k B := Module.finite_of_matrix (Fin m) (Fin m)
  have : IsArtinianRing B := .of_finite k B
  obtain ⟨p, hp, D, _, _, ⟨wdbA⟩⟩ := exists_algEquiv_matrix_divisionRing k (R := A)
  obtain ⟨q, hq, D', _, _, ⟨wdbB⟩⟩ := exists_algEquiv_matrix_divisionRing k (R := B)
  obtain ⟨isoD⟩ := wedderburn_artin_divisionring_unique k (Matrix (Fin n) (Fin n) A)
    (wdbA.mapMatrix.trans <| Matrix.compFinAlgEquiv n p D k)
    (e.trans <| wdbB.mapMatrix.trans <| Matrix.compFinAlgEquiv m q D' k)
  exact ⟨D, _, _, p, q, hp, hq, ⟨wdbA⟩, ⟨wdbB.trans isoD.symm.mapMatrix⟩⟩

end IsSimpleRing
