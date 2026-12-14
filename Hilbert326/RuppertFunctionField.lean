module

public import Hilbert326.FractionDerivation
public import Hilbert326.RuppertConstants
public import Hilbert326.RuppertEquation
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! The tangent derivation on the function field of an irreducible plane
curve. -/

public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial
open scoped nonZeroDivisors

variable {k : Type*} [Field k]

/-- The defining principal ideal of the affine plane curve. -/
def planeEquationIdeal (F : MvPolynomial (Fin 2) k) : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {F}

instance (F : MvPolynomial (Fin 2) k) [Fact (Irreducible F)] :
    (planeEquationIdeal F).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime (irreducible_iff_prime.mp Fact.out)

abbrev planeEquationRing (F : MvPolynomial (Fin 2) k) :=
  MvPolynomial (Fin 2) k ⧸ planeEquationIdeal F

abbrev planeEquationField (F : MvPolynomial (Fin 2) k) :=
  FractionRing (planeEquationRing F)

/-- The specialization map into the generic point of the affine curve. -/
def planeEquationMap (F : MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 2) k →ₐ[k] planeEquationField F :=
  (IsScalarTower.toAlgHom k (planeEquationRing F) (planeEquationField F)).comp
    (Ideal.Quotient.mkₐ k (planeEquationIdeal F))

theorem planeEquationMap_eq_zero_iff (F : MvPolynomial (Fin 2) k) [Fact (Irreducible F)]
    (G : MvPolynomial (Fin 2) k) : planeEquationMap F G = 0 ↔ F ∣ G := by
  change algebraMap (planeEquationRing F) (planeEquationField F)
    (Ideal.Quotient.mk (planeEquationIdeal F) G) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective (planeEquationRing F) (planeEquationField F)),
    Ideal.Quotient.eq_zero_iff_mem, planeEquationIdeal, Ideal.mem_span_singleton]

/-- The vector field tangent to the defining equation, acting first on
polynomials. -/
def ruppertTangent (i j : Fin 2) (F : MvPolynomial (Fin 2) k) :
    Derivation k (MvPolynomial (Fin 2) k) (MvPolynomial (Fin 2) k) :=
  pderiv j F • pderiv i - pderiv i F • pderiv j

@[simp] theorem ruppertTangent_apply (i j : Fin 2) (F G : MvPolynomial (Fin 2) k) :
    ruppertTangent i j F G = pderiv j F * pderiv i G - pderiv i F * pderiv j G := by
  rfl

private theorem ruppertTangent_preserves_ideal (i j : Fin 2) (F : MvPolynomial (Fin 2) k)
    (G : MvPolynomial (Fin 2) k) (hG : Ideal.Quotient.mkₐ k (planeEquationIdeal F) G = 0) :
    Ideal.Quotient.mkₐ k (planeEquationIdeal F) (ruppertTangent i j F G) = 0 := by
  change Ideal.Quotient.mk (planeEquationIdeal F) G = 0 at hG
  change Ideal.Quotient.mk (planeEquationIdeal F) (ruppertTangent i j F G) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, planeEquationIdeal, Ideal.mem_span_singleton] at hG ⊢
  obtain ⟨A, rfl⟩ := hG
  refine ⟨ruppertTangent i j F A, ?_⟩
  simp only [ruppertTangent_apply, pderiv_mul]
  ring

private def ruppertCoordinateDerivation (i j : Fin 2) (F : MvPolynomial (Fin 2) k) :
    Derivation k (planeEquationRing F) (planeEquationRing F) :=
  Derivation.liftOfSurjective (f := Ideal.Quotient.mkₐ k (planeEquationIdeal F))
    (Ideal.Quotient.mkₐ_surjective k _)
    (d := ruppertTangent i j F) (ruppertTangent_preserves_ideal i j F)

/-- The tangent derivation on the function field. -/
def ruppertFieldDerivation (i j : Fin 2) (F : MvPolynomial (Fin 2) k) [Fact (Irreducible F)] :
    Derivation k (planeEquationField F) (planeEquationField F) :=
  fractionDerivation ((Algebra.linearMap (planeEquationRing F) (planeEquationField F)).compDer
    (ruppertCoordinateDerivation i j F))

@[simp] theorem ruppertFieldDerivation_planeEquationMap (i j : Fin 2)
    (F : MvPolynomial (Fin 2) k) [Fact (Irreducible F)] (G : MvPolynomial (Fin 2) k) :
    ruppertFieldDerivation i j F (planeEquationMap F G) =
      planeEquationMap F (ruppertTangent i j F G) := by
  unfold ruppertFieldDerivation
  change fractionDerivation _ (algebraMap (planeEquationRing F) (planeEquationField F)
    (Ideal.Quotient.mkₐ k (planeEquationIdeal F) G)) = _
  rw [fractionDerivation_algebraMap]
  change algebraMap (planeEquationRing F) (planeEquationField F)
    (ruppertCoordinateDerivation i j F (Ideal.Quotient.mkₐ k (planeEquationIdeal F) G)) = _
  have h := Derivation.liftOfSurjective_apply (f := Ideal.Quotient.mkₐ k (planeEquationIdeal F))
    (Ideal.Quotient.mkₐ_surjective k _) (ruppertTangent_preserves_ideal i j F) G
  rw [ruppertCoordinateDerivation, h]
  rfl

private theorem planeEquationMap_aeval (F : MvPolynomial (Fin 2) k) :
    MvPolynomial.aeval (fun i : Fin 2 => planeEquationMap F (X i)) = planeEquationMap F := by
  ext i
  simp

/-- The two affine coordinate functions satisfy the nonzero relation F.
As they generate the function field, it has transcendence degree at most one. -/
theorem trdeg_planeEquationField_le_one (F : MvPolynomial (Fin 2) k) [Fact (Irreducible F)] :
    Algebra.trdeg k (planeEquationField F) ≤ 1 := by
  let x (i : Fin 2) := planeEquationMap F (X i)
  let S := Algebra.adjoin k (Set.range x)
  let A := planeEquationRing F
  let L := planeEquationField F
  have mem_adjoin (a : A) : algebraMap A L a ∈ S := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (planeEquationIdeal F) a
    change planeEquationMap F f ∈ Algebra.adjoin k (Set.range x)
    rw [Algebra.adjoin_range_eq_range_aeval, planeEquationMap_aeval F]
    exact ⟨_, rfl⟩
  haveI : Algebra.IsAlgebraic S L := ⟨fun z => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A z
    let a' : S := ⟨algebraMap A L a, mem_adjoin a⟩
    let b' : S := ⟨algebraMap A L b, mem_adjoin b⟩
    have hbL : algebraMap A L b ≠ 0 := fun h => mem_nonZeroDivisors_iff_ne_zero.mp hb
      (IsFractionRing.injective A L (by simpa only [map_zero] using h))
    have hb' : b' ≠ 0 := fun h => hbL (congrArg Subtype.val h)
    refine ⟨Polynomial.C b' * Polynomial.X - Polynomial.C a', ?_, ?_⟩
    · intro he
      have hc := congrArg (fun P : Polynomial S => P.coeff 1) he
      exact hb' (by simpa [Polynomial.coeff_mul_X] using hc)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change algebraMap A L b * (algebraMap A L a / algebraMap A L b) - algebraMap A L a = 0
      rw [mul_comm, div_mul_cancel₀ _ hbL, sub_self]⟩
  by_contra! h
  have h2 : 2 ≤ Algebra.trdeg k L := Cardinal.two_le_iff_one_lt.mpr h
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite k x
    (by simpa [Cardinal.mk_fin] using h2)
  have hn : F ≠ 0 := (Fact.out : Irreducible F).ne_zero
  have hk : MvPolynomial.aeval x F = 0 := by
    change MvPolynomial.aeval (fun i : Fin 2 => planeEquationMap F (X i)) F = 0
    rw [planeEquationMap_aeval F]
    exact (planeEquationMap_eq_zero_iff F F).mpr dvd_rfl
  exact hn (hb.1.eq_zero_of_aeval_eq_zero F hk)

end Hilbert326.Revised
