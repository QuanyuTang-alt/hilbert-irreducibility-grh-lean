module

public import Hilbert326.BinaryBasis

/-! The actual squarefree specialization algebra and its product decomposition.
The factors are residue fields of the finite algebra, not assumed number fields. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial

/-- The rational algebra presented by an integral polynomial. -/
abbrev fiberAlgebra (f : ℤ[X]) := AdjoinRoot (f.map (Int.castRingHom ℚ))

/-- The specialization algebra is finite-dimensional, with dimension deg f. -/
theorem fiberAlgebra_finite (f : ℤ[X]) (hf : f ≠ 0) : Module.Finite ℚ (fiberAlgebra f) :=
  Module.Finite.of_basis (rationalPowerBasis f hf)

/-- Squarefreeness of the actual rational polynomial makes its quotient reduced. -/
theorem fiberAlgebra_reduced (f : ℤ[X]) (hs : Squarefree (f.map (Int.castRingHom ℚ))) :
    IsReduced (fiberAlgebra f) := by
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_iff_span_singleton.mp hs.isRadical)

/-- A finite algebra over the rationals is Artinian. -/
theorem fiberAlgebra_artinian (f : ℤ[X]) (hf : f ≠ 0) : IsArtinianRing (fiberAlgebra f) := by
  letI := fiberAlgebra_finite f hf
  exact IsArtinianRing.of_finite ℚ _

/-- The actual fields of the product decomposition. -/
abbrev fiberField (f : ℤ[X]) (I : MaximalSpectrum (fiberAlgebra f)) :=
  fiberAlgebra f ⧸ I.asIdeal

/-- The exact product decomposition supplied by the reduced Artinian algebra. -/
def fiberAlgebraEquiv (f : ℤ[X]) (hf : f ≠ 0)
    (hs : Squarefree (f.map (Int.castRingHom ℚ))) :
    fiberAlgebra f ≃ₐ[ℚ] (∀ I : MaximalSpectrum (fiberAlgebra f), fiberField f I) := by
  letI := fiberAlgebra_finite f hf
  letI := fiberAlgebra_artinian f hf
  letI := fiberAlgebra_reduced f hs
  exact (IsArtinianRing.equivPi (fiberAlgebra f)).restrictScalars ℚ

/-- Each component is a field. -/
@[instance_reducible] noncomputable def fiberFieldField (f : ℤ[X]) (I : MaximalSpectrum (fiberAlgebra f)) :
    Field (fiberField f I) := by
  letI := I.isMaximal
  exact Ideal.Quotient.field I.asIdeal

/-- The component fields are finite-dimensional, proved from the original presentation. -/
theorem fiberField_finite (f : ℤ[X]) (hf : f ≠ 0) (I : MaximalSpectrum (fiberAlgebra f)) :
    Module.Finite ℚ (fiberField f I) := by
  letI := fiberAlgebra_finite f hf
  exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℚ I.asIdeal).toLinearMap
    (Ideal.Quotient.mk_surjective)

/-- Each component is genuinely a number field. -/
theorem fiberField_numberField (f : ℤ[X]) (hf : f ≠ 0) (I : MaximalSpectrum (fiberAlgebra f)) :
    letI := fiberFieldField f I
    NumberField (fiberField f I) := by
  letI := fiberFieldField f I
  let A : Algebra ℚ (fiberField f I) := inferInstance
  letI hC : CharZero (fiberField f I) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (fiberField f I)).injective
  have hF : @Module.Finite ℚ (fiberField f I) _ _ A.toModule := fiberField_finite f hf I
  have hA : A = @DivisionRing.toRatAlgebra (fiberField f I)
      (fiberFieldField f I).toDivisionRing hC := Subsingleton.elim _ _
  exact {
    to_charZero := hC
    to_finiteDimensional := by
      change @Module.Finite ℚ (fiberField f I) _ _
        (@DivisionRing.toRatAlgebra (fiberField f I) (fiberFieldField f I).toDivisionRing hC).toModule
      rw [← hA]
      exact hF
  }

/-- The sum of the actual component degrees is exactly the polynomial degree. -/
theorem fiberField_sum_finrank (f : ℤ[X]) (hf : f ≠ 0)
    (hs : Squarefree (f.map (Int.castRingHom ℚ))) :
    ∑ᶠ I : MaximalSpectrum (fiberAlgebra f), Module.finrank ℚ (fiberField f I) = f.natDegree := by
  letI := fiberAlgebra_artinian f hf
  letI := Fintype.ofFinite (MaximalSpectrum (fiberAlgebra f))
  letI (I : MaximalSpectrum (fiberAlgebra f)) := fiberField_finite f hf I
  rw [finsum_eq_sum_of_fintype, ← Module.finrank_pi_fintype]
  rw [← (fiberAlgebraEquiv f hf hs).toLinearEquiv.finrank_eq]
  exact (Module.finrank_eq_card_basis (rationalPowerBasis f hf)).trans (Fintype.card_fin _)

/-- Each triangular basis value is integral in every component field. -/
theorem fiberField_binaryBasis_integral (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree)
    (I : MaximalSpectrum (fiberAlgebra f)) (j : Fin f.natDegree) :
    IsIntegral ℤ (Ideal.Quotient.mk I.asIdeal (rationalBinaryBasis f hf hn j)) := by
  letI := fiberFieldField f I
  rw [rationalBinaryBasis_eval, ringHom_eval₂_intCastRingHom]
  apply binaryBasisPolynomial_eval_integral f _ _ j (Nat.le_of_lt j.isLt)
  have h := congrArg (Ideal.Quotient.mk I.asIdeal) (AdjoinRoot.eval₂_root (f.map (Int.castRingHom ℚ)))
  have he : f.eval₂ (Int.castRingHom (fiberAlgebra f))
      (AdjoinRoot.root (f.map (Int.castRingHom ℚ))) = 0 := by
    have heHom : (AdjoinRoot.of (f.map (Int.castRingHom ℚ))).comp (Int.castRingHom ℚ) =
        Int.castRingHom (fiberAlgebra f) := Subsingleton.elim _ _
    simpa only [eval₂_map, heHom] using
      AdjoinRoot.eval₂_root (f.map (Int.castRingHom ℚ))
  simpa only [ringHom_eval₂_intCastRingHom, map_zero] using
    congrArg (Ideal.Quotient.mk I.asIdeal) he

end Hilbert326.Revised
