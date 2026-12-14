module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! The constant field of a nonzero derivation of a function field of one
variable over an algebraically closed field of characteristic zero. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial

universe u v

variable {k : Type u} {L : Type v} [Field k] [Field L] [Algebra k L]

/-- The elements killed by the derivation form an intermediate field. -/
def derivationConstantField (D : Derivation k L L) : IntermediateField k L where
  carrier := {x | D x = 0}
  zero_mem' := D.map_zero
  one_mem' := D.map_one_eq_zero
  add_mem' {a b} ha hb := by
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  mul_mem' {a b} ha hb := by
    change D a = 0 at ha
    change D b = 0 at hb
    change D (a * b) = 0
    rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  inv_mem' a ha := by
    change D a = 0 at ha
    change D a⁻¹ = 0
    rw [D.leibniz_inv, ha, smul_zero]
  algebraMap_mem' := D.map_algebraMap

/-- The polynomial chain rule over an intermediate ring killed by the
derivation. -/
theorem derivation_aeval_of_constants {A : Type*} [CommRing A] [Algebra A L]
    (D : Derivation k L L) (hA : ∀ a : A, D (algebraMap A L a) = 0)
    (x : L) (P : A[X]) :
    D (aeval x P) = aeval x (derivative P) * D x := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [map_add, ihP, ihQ, add_mul]
  | monomial n a =>
    simp only [aeval_monomial, derivative_monomial, D.leibniz, D.leibniz_pow,
      hA, smul_zero, add_zero, zero_add, smul_eq_mul, map_mul, map_natCast]
    ring

/-- An algebraic element of an extension of the field of constants is
annihilated by the derivation in characteristic zero. -/
theorem derivation_eq_zero_of_isAlgebraic_constantField
    [CharZero L] (D : Derivation k L L) {x : L}
    (hx : IsAlgebraic (derivationConstantField D) x) : D x = 0 := by
  let A := derivationConstantField D
  have hI : IsIntegral A x := hx.isIntegral
  have hP := derivation_aeval_of_constants D (A := A) (fun a => a.property) x (minpoly A x)
  rw [minpoly.aeval, map_zero] at hP
  have hsep : (minpoly A x).Separable := (minpoly.irreducible hI).separable
  have hn := hsep.aeval_derivative_ne_zero (minpoly.aeval A x)
  exact (mul_eq_zero.mp hP.symm).resolve_left hn

/-- For a nonzero derivation on a characteristic-zero function field of
transcendence degree at most one, every constant is algebraic over the base. -/
theorem isAlgebraic_of_derivation_eq_zero_of_trdeg_le_one [CharZero L]
    (D : Derivation k L L) (hD : D ≠ 0) (hL : Algebra.trdeg k L ≤ 1) {x : L} (hx : D x = 0) :
    IsAlgebraic k x := by
  by_contra h
  have hi : AlgebraicIndependent k (fun _ : PUnit.{v+1} => x) := algebraicIndependent_unique_type_iff.mpr h
  have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hL)
  let A := derivationConstantField D
  have hr : Set.range (fun _ : PUnit.{v+1} => x) = {x} := by simp
  have hsub : Algebra.adjoin k (Set.range (fun _ : PUnit.{v+1} => x)) ≤ A.toSubalgebra := by
    rw [hr, Algebra.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr hx
  apply hD
  ext y
  have hy : IsAlgebraic (Algebra.adjoin k (Set.range (fun _ : PUnit.{v+1} => x))) y := hb.isAlgebraic.1 y
  exact derivation_eq_zero_of_isAlgebraic_constantField D (hy.tower_top_of_subalgebra_le hsub)

/-- Over an algebraically closed base, the derivation constants of a function
field of one variable are exactly the elements of the base. -/
theorem exists_algebraMap_eq_of_derivation_eq_zero_of_trdeg_le_one [IsAlgClosed k] [CharZero L]
    (D : Derivation k L L) (hD : D ≠ 0) (hL : Algebra.trdeg k L ≤ 1) {x : L} (hx : D x = 0) :
    ∃ c : k, algebraMap k L c = x := by
  have hi := (isAlgebraic_of_derivation_eq_zero_of_trdeg_le_one D hD hL hx).isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  have h := minpoly.aeval k x
  rw [Polynomial.eq_X_add_C_of_degree_eq_one hd, (minpoly.monic hi).leadingCoeff,
      Polynomial.C_1, one_mul, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      add_eq_zero_iff_eq_neg] at h
  exact ⟨-((minpoly k x).coeff 0), by rw [map_neg, ← h]⟩

end Hilbert326.Revised
