module

public import Hilbert326.PrimitiveFiber
public import Hilbert326.ComponentGalois

/-! Generic irreducibility gives the actual primitive bivariate curve over ℚ,
via Gauss's lemma and localization of the integer coefficient ring. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial UniqueFactorizationMonoid

/-- The primitive presentation is irreducible over ℤ[X][Y], not merely in the
rational function field. -/
theorem primitiveFiber_asY_irreducible (P : Bivariate)
    (hi : Irreducible (genericFiber P)) : Irreducible (asY (primitiveFiber P)) := by
  let φ : ℤ[X] →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp
      (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
  have hp : (asY (primitiveFiber P)).IsPrimitive := by
    rw [asY_primitiveFiber]
    exact (asY P).isPrimitive_primPart
  exact hp.irreducible_of_irreducible_map_of_injective hφ (genericFiber_irreducible_primitive P hi)

/-- Irreducibility of the actual primitive multivariate polynomial over ℤ. -/
theorem primitiveFiber_irreducible_int (P : Bivariate)
    (hi : Irreducible (genericFiber P)) : Irreducible (primitiveFiber P) := by
  have h := primitiveFiber_asY_irreducible P hi
  change Irreducible (asYEquiv (primitiveFiber P)) at h
  exact (MulEquiv.irreducible_iff asYEquiv).mp h

/-- Positive Y-degree precludes constant bivariate polynomials. -/
theorem positive_yDegree_not_constant (P : Bivariate) (hP : 0 < yDegree P) (a : ℤ) :
    P ≠ MvPolynomial.C a := by
  intro he
  have hd : yDegree P = 0 := by
    rw [he]
    simp [yDegree, asY, MvPolynomial.finSuccEquiv, MvPolynomial.optionEquivLeft_apply]
  omega

/-- Rational coefficient localization preserves the irreducibility of the
actual primitive curve. -/
theorem primitiveFiber_irreducible_rat (P : Bivariate)
    (hY : 0 < yDegree P) (hi : Irreducible (genericFiber P)) :
    Irreducible (MvPolynomial.map (Int.castRingHom ℚ) (primitiveFiber P)) := by
  classical
  let F := primitiveFiber P
  have hF : Irreducible F := primitiveFiber_irreducible_int P hi
  let M := (nonZeroDivisors ℤ).map (MvPolynomial.C (σ := Fin 2))
  letI := MvPolynomial.algebraMvPolynomial (σ := Fin 2) (R := ℤ) (S := ℚ)
  letI : IsLocalization M (MvPolynomial (Fin 2) ℚ) := MvPolynomial.isLocalization _ _
  have hd : Disjoint (M : Set (MvPolynomial (Fin 2) ℤ)) (Ideal.span {F} : Set _) := by
    apply Set.disjoint_left.mpr
    intro x hx hxf
    obtain ⟨a, ha, rfl⟩ := hx
    have ha0 : a ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp ha
    have hdiv : F ∣ MvPolynomial.C a := Ideal.mem_span_singleton.mp hxf
    obtain ⟨b, hb, hFb⟩ := (MvPolynomial.dvd_C_iff_exists ha0).mp hdiv
    have hFY : 0 < yDegree F := by
      change 0 < yDegree (primitiveFiber P)
      rw [yDegree_primitiveFiber]
      exact hY
    exact positive_yDegree_not_constant F hFY b hFb
  have hI := IsLocalization.isPrime_of_isPrime_disjoint M (MvPolynomial (Fin 2) ℚ)
    (Ideal.span {F}) (Ideal.isPrime_span_singleton_of_prime (irreducible_iff_prime.mp hF)) hd
  rw [Ideal.map_span, Set.image_singleton] at hI
  have hmap : MvPolynomial.map (Int.castRingHom ℚ) F ≠ 0 := by
    exact fun hz => hF.ne_zero (MvPolynomial.map_injective (Int.castRingHom ℚ)
      Int.cast_injective (by simpa using hz))
  apply irreducible_iff_prime.mpr
  apply (Ideal.span_singleton_prime hmap).mp
  have he : algebraMap ℤ ℚ = Int.castRingHom ℚ := by ext z; simp
  simpa only [MvPolynomial.algebraMap_def, he] using hI

/-- Starting only from the manuscript's generic irreducibility and positive
Y-degree, the actual primitive curve has an absolute factor, a true finite
coefficient field of degree at most d, and integral scaled coefficients. -/
theorem primitiveCurve_actual_component (P : Bivariate)
    (hY : 0 < yDegree P) (hi : Irreducible (genericFiber P))
    (m : MonomialOrder (Fin 2)) :
    ∃ g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ),
      g ∈ normalizedComponentSet m (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P)) ∧
      Module.finrank ℚ (componentCoefficientField (k := ℚ) g) ≤ P.totalDegree ∧
      FiniteDimensional ℚ (componentCoefficientField (k := ℚ) g) ∧
      (∀ s, IsIntegral ℤ (((m.leadingCoeff (primitiveFiber P) : ℤ) :
        componentCoefficientField (k := ℚ) g) * (coefficientFieldPolynomial (k := ℚ) g).coeff s)) := by
  let F := primitiveFiber P
  let Q := MvPolynomial.map (Int.castRingHom ℚ) F
  have hQ : Irreducible Q := primitiveFiber_irreducible_rat P hY hi
  let K := AlgebraicClosure ℚ
  have he : MvPolynomial.map (algebraMap ℚ K) Q = MvPolynomial.map (Int.castRingHom K) F := by
    rw [MvPolynomial.map_map]
    have hc : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by ext z; simp
    rw [hc]
  have hmap : MvPolynomial.map (algebraMap ℚ K) Q ≠ 0 := by
    exact fun hz => hQ.ne_zero (MvPolynomial.map_injective (algebraMap ℚ K)
      (algebraMap ℚ K).injective (by simpa using hz))
  obtain ⟨g, hg⟩ := normalizedComponentSet_nonempty m _ hmap
    (coefficientMap_nonunit (algebraMap ℚ K) Q hQ.not_isUnit)
  have hgr := hg
  rw [he] at hgr
  have hF : F ≠ 0 := (primitiveFiber_irreducible_int P hi).ne_zero
  have hP : asY P ≠ 0 := by
    intro hz
    apply hi.ne_zero
    simp [genericFiber, hz]
  have hd := componentCoefficientField_finrank_le_totalDegree m Q hQ g hg
  have hqd : Q.totalDegree = F.totalDegree := by
    have hs := MvPolynomial.support_map_of_injective F (f := Int.castRingHom ℚ) Int.cast_injective
    simp only [Q, MvPolynomial.totalDegree, hs]
  rw [hqd] at hd
  refine ⟨g, hgr, hd.trans (primitiveFiber_totalDegree_le P hP),
    componentCoefficientField_finite (k := ℚ) g, ?_⟩
  exact actual_component_coefficientField_integral m F hF g hgr

end Hilbert326.Revised
