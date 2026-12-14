module

public import Hilbert326.ProductDiscriminant
public import Hilbert326.PolynomialDiscriminant

/-! The trace discriminant of the integral binary-form lattice, expressed in
terms of the actual number-field factors of the specialization algebra. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial Module

/-- The signed discriminant of the component associated to a maximal ideal. -/
def fiberFieldDiscr (f : ℤ[X]) (hf : f ≠ 0) (I : MaximalSpectrum (fiberAlgebra f)) : ℤ := by
  letI := fiberFieldField f I
  letI := fiberField_numberField f hf I
  exact NumberField.discr (fiberField f I)

set_option maxHeartbeats 3000000 in
/-- The triangular trace discriminant is the product of the component
field discriminants times a nonzero integer square. -/
theorem fiber_binary_discr_eq_mul_square (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree)
    (hs : Squarefree (f.map (Int.castRingHom ℚ))) :
    ∃ z : ℤ, z ≠ 0 ∧ Algebra.discr ℚ (rationalBinaryBasis f hf hn) =
      (z : ℚ)^2 * ∏ᶠ I : MaximalSpectrum (fiberAlgebra f), (fiberFieldDiscr f hf I : ℚ) := by
  classical
  let η := MaximalSpectrum (fiberAlgebra f)
  let K := fiberField f
  letI := fiberAlgebra_artinian f hf
  letI : Fintype η := Fintype.ofFinite η
  let u := Fintype.equivFin η
  letI : LinearOrder η := LinearOrder.lift' u u.injective
  let e₀ : fiberAlgebra f ≃+* (∀ i : η, K i) := (fiberAlgebraEquiv f hf hs).toRingEquiv
  letI (i : η) : Field (K i) := fiberFieldField f i
  letI (i : η) : NumberField (K i) := fiberField_numberField f hf i
  letI (i : η) : Module ℚ (K i) := (DivisionRing.toRatAlgebra (R := K i)).toModule
  let e := AlgEquiv.ofCommutes (R := ℚ) e₀ fun q =>
      RingHom.congr_fun (Subsingleton.elim (e₀.toRingHom.comp (algebraMap ℚ _))
        (algebraMap ℚ (∀ i : η, K i))) q
  let eL : fiberAlgebra f ≃ₗ[ℚ] (∀ i : η, K i) :=
    { e₀.toAddEquiv with map_smul' := map_rat_smul e₀.toAddMonoidHom }
  let b := (rationalBinaryBasis f hf hn).map eL
  have hbe : (b : Fin f.natDegree → (∀ i : η, K i)) = e ∘ rationalBinaryBasis f hf hn := by
    funext j
    change b j = eL (rationalBinaryBasis f hf hn j)
    exact Basis.map_apply _ _ _
  have hb (j : Fin f.natDegree) (i : η) : IsIntegral ℤ (b j i) := by
    rw [congrFun hbe j]
    change IsIntegral ℤ (Ideal.Quotient.mk i.asIdeal (rationalBinaryBasis f hf hn j))
    exact fiberField_binaryBasis_integral f hf hn i j
  have hprod : ∃ z : ℤ, z ≠ 0 ∧ Algebra.discr ℚ b =
      (z : ℚ)^2 * ∏ i : η, (NumberField.discr (K i) : ℚ) :=
    product_discr_eq_mul_square (η := η) (ι := Fin f.natDegree) K b (fun j i => hb j i)
  obtain ⟨z, hz, hdisc⟩ := hprod
  refine ⟨z, hz, ?_⟩
  have he : Algebra.discr ℚ (rationalBinaryBasis f hf hn) = Algebra.discr ℚ b := by
    rw [hbe]
    exact Algebra.discr_eq_discr_of_algEquiv _ e
  rw [he, hdisc, finprod_eq_prod_of_fintype]
  rfl

/-- The sum of component log-discriminants is controlled by the actual
trace discriminant of the triangular lattice. -/
theorem fiber_binary_log_discr_le (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree)
    (hs : Squarefree (f.map (Int.castRingHom ℚ))) :
    (∑ᶠ I : MaximalSpectrum (fiberAlgebra f), Real.log |(fiberFieldDiscr f hf I : ℝ)|) ≤
      Real.log |(Algebra.discr ℚ (rationalBinaryBasis f hf hn) : ℝ)| := by
  classical
  letI := fiberAlgebra_artinian f hf
  letI := Fintype.ofFinite (MaximalSpectrum (fiberAlgebra f))
  obtain ⟨z, hz, hdisc⟩ := fiber_binary_discr_eq_mul_square f hf hn hs
  rw [finprod_eq_prod_of_fintype] at hdisc
  have he : (Algebra.discr ℚ (rationalBinaryBasis f hf hn) : ℝ) =
      (z : ℝ)^2 * ∏ I : MaximalSpectrum (fiberAlgebra f), (fiberFieldDiscr f hf I : ℝ) := by
    exact_mod_cast hdisc
  have hD (I : MaximalSpectrum (fiberAlgebra f)) : (fiberFieldDiscr f hf I : ℝ) ≠ 0 := by
    letI := fiberFieldField f I
    letI := fiberField_numberField f hf I
    exact_mod_cast NumberField.discr_ne_zero (fiberField f I)
  rw [finsum_eq_sum_of_fintype, he, abs_mul, abs_pow, Finset.abs_prod]
  rw [← Real.log_prod (fun I _ => abs_ne_zero.mpr (hD I))]
  have hzR : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have hP : 0 < ∏ I : MaximalSpectrum (fiberAlgebra f), |(fiberFieldDiscr f hf I : ℝ)| :=
    Finset.prod_pos (fun I _ => abs_pos.mpr (hD I))
  have hz2 : (1 : ℝ) ≤ |(z : ℝ)| ^ 2 := by nlinarith
  exact Real.log_le_log hP (le_mul_of_one_le_left hP.le hz2)

/-- The exact logarithmic discriminant budget for the actual finite algebra. -/
theorem fiber_log_discr_le (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) :
    (∑ᶠ I : MaximalSpectrum (fiberAlgebra f), Real.log |(fiberFieldDiscr f hf I : ℝ)|) ≤
      Real.log |(f.discr : ℝ)| := by
  simpa only [rationalBinaryBasis_abs_discr_eq f hf hn hs] using
    fiber_binary_log_discr_le f hf hn hs.squarefree

end Hilbert326.Revised
