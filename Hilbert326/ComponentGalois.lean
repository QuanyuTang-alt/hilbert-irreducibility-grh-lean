module

public import Hilbert326.NormalizedComponents

/-! Coefficientwise descent and actual finite sets of normalized factors. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial UniqueFactorizationMonoid

/-- A polynomial fixed coefficientwise by the Galois group really descends to
its ground field. The preimage polynomial is constructed, not assumed. -/
theorem polynomial_descent_of_galois_fixed {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsGalois k K] (f : MvPolynomial σ K)
    (h : ∀ τ : K ≃ₐ[k] K, MvPolynomial.map τ.toRingHom f = f) :
    ∃ g : MvPolynomial σ k, MvPolynomial.map (algebraMap k K) g = f := by
  apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨s, hs, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
  apply InfiniteGalois.mem_range_algebraMap_iff_fixed _ |>.mpr
  intro τ
  have H := congrArg (fun g : MvPolynomial σ K => g.coeff s) (h τ)
  rw [MvPolynomial.coeff_map] at H
  have he : τ.toRingHom (f.coeff s) = τ (f.coeff s) := rfl
  exact he.symm.trans H

/-- Normalized divisors of a nonzero multivariate polynomial form a finite
set, even though the coefficient field has infinitely many units. -/
theorem finite_normalized_divisors {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (f : MvPolynomial σ K) (hf : f ≠ 0) :
    Set.Finite {g : MvPolynomial σ K | m.Monic g ∧ g ∣ f} := by
  classical
  let y := Associates.mk f
  have hy : y ≠ 0 := Associates.mk_ne_zero.mpr hf
  letI := UniqueFactorizationMonoid.fintypeSubtypeDvd y hy
  let i : {g : MvPolynomial σ K // m.Monic g ∧ g ∣ f} → {a : Associates (MvPolynomial σ K) // a ∣ y} :=
    fun g => ⟨Associates.mk g.val, Associates.mk_dvd_mk.mpr g.property.2⟩
  have hi : Function.Injective i := by
    intro g h he
    apply Subtype.ext
    apply normalized_component_eq_of_associated m g.val h.val g.property.1 h.property.1
    apply Associates.mk_eq_mk_iff_associated.mp
    exact congrArg Subtype.val he
  exact Set.finite_coe_iff.mp (Finite.of_injective i hi)

/-- The actual set of normalized irreducible factors. -/
def normalizedComponentSet {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (f : MvPolynomial σ K) : Set (MvPolynomial σ K) :=
  {g | Irreducible g ∧ m.Monic g ∧ g ∣ f}

theorem finite_normalizedComponentSet {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (f : MvPolynomial σ K) (hf : f ≠ 0) :
    (normalizedComponentSet m f).Finite := by
  exact (finite_normalized_divisors m f hf).subset (fun g hg => ⟨hg.2.1, hg.2.2⟩)

/-- Coefficient automorphisms preserve the actual normalized irreducible
factor set of a ground-field polynomial. -/
theorem normalizedComponentSet_map_iff {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] (m : MonomialOrder σ) (F : MvPolynomial σ k)
    (τ : K ≃ₐ[k] K) (g : MvPolynomial σ K) :
    MvPolynomial.map τ.toRingHom g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F) ↔
      g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F) := by
  have hfix : MvPolynomial.map τ.toRingHom (MvPolynomial.map (algebraMap k K) F) =
      MvPolynomial.map (algebraMap k K) F := by
    rw [MvPolynomial.map_map]
    have he : τ.toRingHom.comp (algebraMap k K) = algebraMap k K := by
      ext c
      exact τ.commutes c
    rw [he]
  have hirr : Irreducible (MvPolynomial.map τ.toRingHom g) ↔ Irreducible g := by
    simpa only [MvPolynomial.mapEquiv_apply, RingEquiv.toRingHom_eq_coe] using
      (MulEquiv.irreducible_iff (MvPolynomial.mapEquiv σ τ.toRingEquiv) (x := g))
  have hmon : m.Monic (MvPolynomial.map τ.toRingHom g) ↔ m.Monic g := by
    rw [MonomialOrder.Monic, monomialLeadingCoeff_map m τ.toRingHom τ.injective]
    change τ (m.leadingCoeff g) = 1 ↔ m.leadingCoeff g = 1
    constructor
    · intro h
      apply τ.injective
      exact h.trans (by simp)
    · intro h
      rw [h]
      exact map_one τ
  have hdvd : MvPolynomial.map τ.toRingHom g ∣ MvPolynomial.map (algebraMap k K) F ↔
      g ∣ MvPolynomial.map (algebraMap k K) F := by
    conv_lhs => rhs; rw [← hfix]
    simpa only [MvPolynomial.mapEquiv_apply, RingEquiv.toRingHom_eq_coe] using
      (map_dvd_iff (MvPolynomial.mapEquiv σ τ.toRingEquiv)
        (a := g) (b := MvPolynomial.map (algebraMap k K) F))
  exact and_congr hirr (and_congr hmon hdvd)

/-- A finite set of distinct normalized irreducible divisors has a product
that divides the actual polynomial, without a squarefreeness premise. -/
theorem normalized_component_product_dvd {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (f : MvPolynomial σ K) (S : Finset (MvPolynomial σ K))
    (hS : ∀ g ∈ S, g ∈ normalizedComponentSet m f) :
    (∏ g ∈ S, g) ∣ f := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro g hg h hh hne
    apply (hS g hg).1.isRelPrime_iff_not_dvd.mpr
    intro hd
    apply hne
    apply normalized_component_eq_of_associated m g h (hS g hg).2.1 (hS h hh).2.1
    exact (hS g hg).1.associated_of_dvd (hS h hh).1 hd
  · intro g hg
    exact (hS g hg).2.2

/-- Products over a finite automorphism-invariant set really are fixed
polynomials. -/
theorem invariant_component_product {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] (S : Finset (MvPolynomial σ K))
    (hS : ∀ τ : K ≃ₐ[k] K, ∀ g, MvPolynomial.map τ.toRingHom g ∈ S ↔ g ∈ S) :
    ∀ τ : K ≃ₐ[k] K, MvPolynomial.map τ.toRingHom (∏ g ∈ S, g) = ∏ g ∈ S, g := by
  classical
  intro τ
  rw [map_prod]
  exact Finset.prod_bij (i := fun g _ => MvPolynomial.map τ.toRingHom g)
    (fun g hg => (hS τ g).mpr hg)
    (fun g _ h _ he => MvPolynomial.map_injective τ.toRingHom τ.injective he)
    (fun g hg => ⟨MvPolynomial.map τ.symm.toRingHom g,
      (hS τ.symm g).mpr hg, by
        ext s
        simp only [MvPolynomial.coeff_map]
        exact τ.apply_symm_apply (g.coeff s)⟩)
    (fun _ _ => rfl)

/-- A nonempty invariant set of normalized irreducible divisors of an
irreducible ground-field polynomial has product associated to that polynomial.
Both factors in the ground-field decomposition are produced by Galois descent. -/
theorem invariant_component_product_associated {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsGalois k K] (m : MonomialOrder σ)
    (F : MvPolynomial σ k) (hF : Irreducible F)
    (S : Finset (MvPolynomial σ K)) (hne : S.Nonempty)
    (hS : ∀ g ∈ S, g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F))
    (hinv : ∀ τ : K ≃ₐ[k] K, ∀ g, MvPolynomial.map τ.toRingHom g ∈ S ↔ g ∈ S) :
    Associated (∏ g ∈ S, g) (MvPolynomial.map (algebraMap k K) F) := by
  classical
  let A := ∏ g ∈ S, g
  have hA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun g hg => (hS g hg).1.ne_zero)
  have hfix : ∀ τ : K ≃ₐ[k] K, MvPolynomial.map τ.toRingHom A = A :=
    invariant_component_product S hinv
  obtain ⟨B, hB⟩ := normalized_component_product_dvd m _ S hS
  have hBfix : ∀ τ : K ≃ₐ[k] K, MvPolynomial.map τ.toRingHom B = B := by
    intro τ
    have H := congrArg (MvPolynomial.map τ.toRingHom) hB
    have hFfix : MvPolynomial.map τ.toRingHom (MvPolynomial.map (algebraMap k K) F) =
        MvPolynomial.map (algebraMap k K) F := by
      rw [MvPolynomial.map_map]
      have he : τ.toRingHom.comp (algebraMap k K) = algebraMap k K := by
        ext c
        exact τ.commutes c
      rw [he]
    rw [hFfix, map_mul, hfix τ, hB] at H
    exact mul_left_cancel₀ hA H.symm
  obtain ⟨a, ha⟩ := polynomial_descent_of_galois_fixed A hfix
  obtain ⟨b, hb⟩ := polynomial_descent_of_galois_fixed B hBfix
  have hFab : F = a * b := by
    apply MvPolynomial.map_injective (algebraMap k K) (FaithfulSMul.algebraMap_injective k K)
    rw [map_mul, ha, hb]
    exact hB
  have haunit : ¬IsUnit a := by
    intro hu
    have hAu : IsUnit A := ha ▸ hu.map (MvPolynomial.map (algebraMap k K))
    obtain ⟨g, hg⟩ := hne
    exact (hS g hg).1.not_isUnit (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem _ hg) hAu)
  have hbunit : IsUnit b := (hF.isUnit_or_isUnit hFab).resolve_left haunit
  obtain ⟨u, hu⟩ := hbunit.map (MvPolynomial.map (algebraMap k K))
  refine ⟨u, ?_⟩
  rw [hu, hb]
  exact hB.symm

/-- Actual coefficientwise conjugates of a polynomial. -/
def coefficientConjugates {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    (g : MvPolynomial σ K) : Set (MvPolynomial σ K) :=
  Set.range (fun τ : K ≃ₐ[k] K => MvPolynomial.map τ.toRingHom g)

/-- Conjugates of a normalized irreducible factor lie in the actual factor set. -/
theorem coefficientConjugates_subset_components {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] (m : MonomialOrder σ) (F : MvPolynomial σ k)
    (g : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F)) :
    coefficientConjugates (k := k) g ⊆
      normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F) := by
  rintro h ⟨τ, rfl⟩
  exact (normalizedComponentSet_map_iff m F τ g).mpr hg

theorem coefficientConjugates_finite {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] (m : MonomialOrder σ) (F : MvPolynomial σ k) (hF : F ≠ 0)
    (g : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F)) :
    (coefficientConjugates (k := k) g).Finite := by
  apply (finite_normalizedComponentSet m _ (by
    exact fun h => hF (MvPolynomial.map_injective (algebraMap k K)
      (FaithfulSMul.algebraMap_injective k K) (by simpa using h)))).subset
  exact coefficientConjugates_subset_components m F g hg

/-- The conjugate set is invariant under every coefficient automorphism. -/
theorem coefficientConjugates_map_iff {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] (g h : MvPolynomial σ K) (τ : K ≃ₐ[k] K) :
    MvPolynomial.map τ.toRingHom h ∈ coefficientConjugates (k := k) g ↔
      h ∈ coefficientConjugates (k := k) g := by
  constructor
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ.trans τ.symm, ?_⟩
    ext s
    have H := congrArg (fun p : MvPolynomial σ K => p.coeff s) hρ
    simp only [MvPolynomial.coeff_map] at H ⊢
    have H' : ρ (g.coeff s) = τ (h.coeff s) := H
    change τ.symm (ρ (g.coeff s)) = h.coeff s
    rw [H']
    exact τ.symm_apply_apply _
  · rintro ⟨ρ, rfl⟩
    refine ⟨ρ.trans τ, ?_⟩
    ext s
    simp only [MvPolynomial.coeff_map]
    rfl

/-- Every normalized irreducible factor of an irreducible ground-field
polynomial is a coefficientwise conjugate of any one of its factors. -/
theorem normalized_components_single_orbit {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsGalois k K] (m : MonomialOrder σ)
    (F : MvPolynomial σ k) (hF : Irreducible F) (g h : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F))
    (hh : h ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F)) :
    ∃ τ : K ≃ₐ[k] K, MvPolynomial.map τ.toRingHom g = h := by
  classical
  let O := coefficientConjugates (k := k) g
  have hO := coefficientConjugates_finite m F hF.ne_zero g hg
  let S := hO.toFinset
  have hmem (p : MvPolynomial σ K) : p ∈ S ↔ p ∈ O := hO.mem_toFinset
  have hsub : ∀ p ∈ S, p ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F) :=
    fun p hp => coefficientConjugates_subset_components m F g hg ((hmem p).mp hp)
  have hne : S.Nonempty := by
    refine ⟨g, (hmem g).mpr ⟨AlgEquiv.refl, ?_⟩⟩
    ext s
    simp only [MvPolynomial.coeff_map]
    rfl
  have hinv : ∀ τ : K ≃ₐ[k] K, ∀ p, MvPolynomial.map τ.toRingHom p ∈ S ↔ p ∈ S := by
    intro τ p
    rw [hmem, hmem]
    exact coefficientConjugates_map_iff g p τ
  have hassoc := invariant_component_product_associated m F hF S hne hsub hinv
  have hd : h ∣ ∏ p ∈ S, p := hassoc.dvd_iff_dvd_right.mpr hh.2.2
  obtain ⟨p, hp, hhp⟩ := (irreducible_iff_prime.mp hh.1).exists_mem_finset_dvd hd
  have he : h = p := normalized_component_eq_of_associated m h p hh.2.1 (hsub p hp).2.1
    (hh.1.associated_of_dvd (hsub p hp).1 hhp)
  rw [he]
  exact (hmem p).mp hp

/-- The finite set of all normalized components of a nonunit polynomial is
nonempty. -/
theorem normalizedComponentSet_nonempty {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (f : MvPolynomial σ K) (hf : f ≠ 0) (hnu : ¬IsUnit f) :
    (normalizedComponentSet m f).Nonempty := by
  classical
  letI : StrongNormalizationMonoid (MvPolynomial σ K) := UniqueFactorizationMonoid.strongNormalizationMonoid
  obtain ⟨g, hg⟩ := exists_mem_normalizedFactors hf hnu
  have hi := irreducible_of_normalized_factor g hg
  have ha := monomialNormalize_associated m g hi.ne_zero
  exact ⟨monomialNormalize m g, ha.irreducible_iff.mpr hi,
    monomialNormalize_monic m g hi.ne_zero, ha.dvd_iff_dvd_left.mpr (dvd_of_mem_normalizedFactors hg)⟩

/-- A nonzero polynomial over a field remains nonunit under an injective
coefficient map whenever its total degree is positive. -/
theorem coefficientMap_nonunit {σ k K : Type*} [Field k] [Field K]
    (φ : k →+* K) (F : MvPolynomial σ k) (hF : ¬IsUnit F) :
    ¬IsUnit (MvPolynomial.map φ F) := by
  intro hunit
  obtain ⟨c, hc, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hunit
  have hd : F.totalDegree = 0 := by
    have H := congrArg MvPolynomial.totalDegree he
    rw [MvPolynomial.totalDegree_C] at H
    simpa only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective F φ.injective] using H
  have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  apply hF
  rw [hconst]
  apply IsUnit.map MvPolynomial.C
  apply isUnit_iff_ne_zero.mpr
  intro hz
  have hzero : F = 0 := hconst.trans (by rw [hz, map_zero])
  rw [hzero, map_zero] at hunit
  exact not_isUnit_zero hunit

/-- Over a Galois coefficient extension, irreducibility over the ground field
forces a multiplicity-free factorization by the actual finite factor set. -/
theorem normalizedComponentSet_factorization {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsGalois k K] (m : MonomialOrder σ)
    (F : MvPolynomial σ k) (hF : Irreducible F) :
    let f := MvPolynomial.map (algebraMap k K) F
    let S := (finite_normalizedComponentSet m f (by
      exact fun h => hF.ne_zero (MvPolynomial.map_injective (algebraMap k K)
        (FaithfulSMul.algebraMap_injective k K) (by simpa using h)))).toFinset
    f = MvPolynomial.C (m.leadingCoeff f) * ∏ g ∈ S, g := by
  classical
  intro f S
  have hmem (g : MvPolynomial σ K) : g ∈ S ↔ g ∈ normalizedComponentSet m f :=
    Set.Finite.mem_toFinset _
  have hsub : ∀ g ∈ S, g ∈ normalizedComponentSet m f := fun g hg => (hmem g).mp hg
  have hne : S.Nonempty := by
    obtain ⟨g, hg⟩ := normalizedComponentSet_nonempty m f (by
      exact fun h => hF.ne_zero (MvPolynomial.map_injective (algebraMap k K)
        (FaithfulSMul.algebraMap_injective k K) (by simpa using h)))
      (coefficientMap_nonunit (algebraMap k K) F hF.not_isUnit)
    exact ⟨g, (hmem g).mpr hg⟩
  have hinv : ∀ τ : K ≃ₐ[k] K, ∀ g, MvPolynomial.map τ.toRingHom g ∈ S ↔ g ∈ S := by
    intro τ g
    rw [hmem, hmem]
    exact normalizedComponentSet_map_iff m F τ g
  have ha := invariant_component_product_associated m F hF S hne hsub hinv
  obtain ⟨u, hu⟩ := ha
  obtain ⟨c, hc, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hmon : m.Monic (∏ g ∈ S, g) := MonomialOrder.Monic.prod (fun g hg => (hsub g hg).2.1)
  have hl := congrArg (m.leadingCoeff) hu
  rw [he, m.leadingCoeff_mul, hmon.leadingCoeff_eq_one, one_mul, m.leadingCoeff_C] at hl
  rw [← hl, ← he, mul_comm]
  exact hu.symm

/-- All actual components have one common positive total degree. -/
theorem normalized_components_common_degree {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsGalois k K] (m : MonomialOrder σ)
    (F : MvPolynomial σ k) (hF : Irreducible F) (g h : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F))
    (hh : h ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F)) :
    g.totalDegree = h.totalDegree := by
  obtain ⟨τ, he⟩ := normalized_components_single_orbit m F hF g h hg hh
  rw [← he]
  have hs := MvPolynomial.support_map_of_injective g τ.toRingHom.injective
  simp only [MvPolynomial.totalDegree, hs]

/-- The actual field generated by the nonzero coefficients of a polynomial. -/
def componentCoefficientField {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    (g : MvPolynomial σ K) : IntermediateField k K :=
  IntermediateField.adjoin k (g.coeffs : Set K)

theorem component_coeff_mem {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    (g : MvPolynomial σ K) (s : σ →₀ ℕ) :
    g.coeff s ∈ componentCoefficientField (k := k) g := by
  classical
  by_cases hs : g.coeff s = 0
  · rw [hs]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin k _ (MvPolynomial.coeff_mem_coeffs s hs)

/-- The same actual factor, now with coefficients in its generated field. -/
def coefficientFieldPolynomial {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    (g : MvPolynomial σ K) : MvPolynomial σ (componentCoefficientField (k := k) g) :=
  ∑ s ∈ g.support, MvPolynomial.monomial s ⟨g.coeff s, component_coeff_mem g s⟩

theorem coefficientFieldPolynomial_map {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    (g : MvPolynomial σ K) :
    MvPolynomial.map (componentCoefficientField (k := k) g).subtype (coefficientFieldPolynomial (k := k) g) = g := by
  classical
  simp only [coefficientFieldPolynomial, map_sum, MvPolynomial.map_monomial]
  exact MvPolynomial.support_sum_monomial_coeff g

/-- Embeddings of the true coefficient field are distinguished by the mapped
factor, since its coefficients generate that field. -/
theorem component_embeddings_injective {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    (g : MvPolynomial σ K) :
    Function.Injective (fun φ : componentCoefficientField (k := k) g →ₐ[k] K =>
      MvPolynomial.map φ.toRingHom (coefficientFieldPolynomial (k := k) g)) := by
  classical
  intro φ ψ he
  apply IntermediateField.adjoin_algHom_ext k
  intro c hc
  obtain ⟨s, hs, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
  have H := congrArg (fun p : MvPolynomial σ K => p.coeff s) he
  simp only [MvPolynomial.coeff_map] at H
  have hcoeff : (coefficientFieldPolynomial (k := k) g).coeff s =
      ⟨g.coeff s, component_coeff_mem g s⟩ := by
    apply Subtype.ext
    have E := congrArg (fun p : MvPolynomial σ K => p.coeff s) (coefficientFieldPolynomial_map (k := k) g)
    rw [MvPolynomial.coeff_map] at E
    exact E
  rw [hcoeff] at H
  exact H

/-- Each embedding of the actual coefficient field extends to a coefficient
automorphism of the normal algebraic ambient field. -/
theorem component_embedding_is_conjugate {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] [Normal k K] (g : MvPolynomial σ K)
    (φ : componentCoefficientField (k := k) g →ₐ[k] K) :
    MvPolynomial.map φ.toRingHom (coefficientFieldPolynomial (k := k) g) ∈
      coefficientConjugates (k := k) g := by
  let τ : K ≃ₐ[k] K := AlgEquiv.ofBijective (φ.liftNormal K) ((φ.liftNormal K).normal_bijective k K K)
  refine ⟨τ, ?_⟩
  change MvPolynomial.map τ.toRingHom g = MvPolynomial.map φ.toRingHom (coefficientFieldPolynomial (k := k) g)
  conv_lhs => rw [← coefficientFieldPolynomial_map (k := k) g]
  rw [MvPolynomial.map_map]
  have he : τ.toRingHom.comp (componentCoefficientField (k := k) g).subtype = φ.toRingHom := by
    ext c
    exact φ.liftNormal_commutes K c
  rw [he]

/-- Every conjugate arises from a genuine embedding of the coefficient field. -/
theorem conjugate_is_component_embedding {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] (g h : MvPolynomial σ K) (hh : h ∈ coefficientConjugates (k := k) g) :
    ∃ φ : componentCoefficientField (k := k) g →ₐ[k] K,
      MvPolynomial.map φ.toRingHom (coefficientFieldPolynomial (k := k) g) = h := by
  obtain ⟨τ, rfl⟩ := hh
  refine ⟨τ.toAlgHom.comp (componentCoefficientField (k := k) g).val, ?_⟩
  change MvPolynomial.map (τ.toAlgHom.comp (componentCoefficientField (k := k) g).val).toRingHom
    (coefficientFieldPolynomial (k := k) g) = MvPolynomial.map τ.toRingHom g
  conv_rhs => rw [← coefficientFieldPolynomial_map (k := k) g]
  rw [MvPolynomial.map_map]
  rfl

/-- The actual coefficient field is finite-dimensional in an algebraic
extension, since the coefficient set is finite. -/
theorem componentCoefficientField_finite {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] [Algebra.IsAlgebraic k K] (g : MvPolynomial σ K) :
    FiniteDimensional k (componentCoefficientField (k := k) g) := by
  classical
  letI : Finite (g.coeffs : Set K) := Finset.finite_toSet _
  exact IntermediateField.finiteDimensional_adjoin (fun c _ => Algebra.IsIntegral.isIntegral c)

/-- For a genuine normalized factor, embeddings of its coefficient field
are in bijection with all actual geometric components. -/
theorem component_embeddings_bijective {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsGalois k K] (m : MonomialOrder σ)
    (F : MvPolynomial σ k) (hF : Irreducible F) (g : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F)) :
    Function.Bijective (fun φ : componentCoefficientField (k := k) g →ₐ[k] K =>
      (⟨MvPolynomial.map φ.toRingHom (coefficientFieldPolynomial (k := k) g),
        coefficientConjugates_subset_components m F g hg
          (component_embedding_is_conjugate g φ)⟩ :
        normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F))) := by
  constructor
  · intro φ ψ he
    exact component_embeddings_injective g (congrArg Subtype.val he)
  · intro h
    obtain ⟨τ, he⟩ := normalized_components_single_orbit m F hF g h.val hg h.property
    obtain ⟨φ, hφ⟩ := conjugate_is_component_embedding g h.val ⟨τ, he⟩
    exact ⟨φ, Subtype.ext hφ⟩

/-- The degree of the actual generated coefficient field equals the number
of actual geometric components, not the degree of a Galois closure. -/
theorem componentCoefficientField_finrank_eq_components {σ k K : Type*}
    [Field k] [Field K] [CharZero k] [Algebra k K] [IsGalois k K] [IsAlgClosed K]
    (m : MonomialOrder σ) (F : MvPolynomial σ k) (hF : Irreducible F)
    (g : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F)) :
    Module.finrank k (componentCoefficientField (k := k) g) =
      Nat.card (normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F)) := by
  letI := componentCoefficientField_finite (k := k) g
  rw [← AlgHom.natCard_of_splits k (componentCoefficientField (k := k) g) K (fun _ => IsAlgClosed.splits _)]
  exact Nat.card_congr (Equiv.ofBijective _ (component_embeddings_bijective m F hF g hg))

/-- The number of actual distinct geometric components times their common
positive degree is the total degree of the original polynomial. -/
theorem component_count_mul_degree {σ k K : Type*} [Field k] [Field K]
    [Algebra k K] [IsGalois k K] (m : MonomialOrder σ)
    (F : MvPolynomial σ k) (hF : Irreducible F) (g : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F)) :
    Nat.card (normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F)) * g.totalDegree =
      F.totalDegree := by
  classical
  let f := MvPolynomial.map (algebraMap k K) F
  have hf : f ≠ 0 := fun h => hF.ne_zero (MvPolynomial.map_injective (algebraMap k K)
    (FaithfulSMul.algebraMap_injective k K) (by simpa using h))
  have hfinite := finite_normalizedComponentSet m f hf
  let S := hfinite.toFinset
  have hmem (h : MvPolynomial σ K) : h ∈ S ↔ h ∈ normalizedComponentSet m f := hfinite.mem_toFinset
  have heq := normalizedComponentSet_factorization (K := K) m F hF
  change f = MvPolynomial.C (m.leadingCoeff f) * ∏ h ∈ S, h at heq
  have hl : m.leadingCoeff f ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hf
  have hd : f.totalDegree = ∑ h ∈ S, h.totalDegree := by
    conv_lhs => rw [heq]
    rw [MvPolynomial.totalDegree_mul_of_isDomain (by simpa using hl)
      (Finset.prod_ne_zero_iff.mpr (fun h hh => ((hmem h).mp hh).1.ne_zero)),
      MvPolynomial.totalDegree_C, zero_add]
    exact component_product_totalDegree S (fun h => h) (fun h hh => ((hmem h).mp hh).1.ne_zero)
  have hc : Nat.card (normalizedComponentSet m f) = S.card :=
    Set.ncard_eq_toFinset_card (normalizedComponentSet m f) hfinite
  have hsum : (∑ h ∈ S, h.totalDegree) = S.card * g.totalDegree := by
    calc
      _ = ∑ _h ∈ S, g.totalDegree := Finset.sum_congr rfl (fun h hh =>
        normalized_components_common_degree m F hF h g ((hmem h).mp hh) hg)
      _ = _ := by simp
  rw [hc, ← hsum, ← hd]
  simp only [f, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective F (algebraMap k K).injective]

/-- The true coefficient field has degree at most the total degree. -/
theorem componentCoefficientField_finrank_le_totalDegree {σ k K : Type*}
    [Field k] [Field K] [CharZero k] [Algebra k K] [IsGalois k K] [IsAlgClosed K]
    (m : MonomialOrder σ) (F : MvPolynomial σ k) (hF : Irreducible F)
    (g : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F)) :
    Module.finrank k (componentCoefficientField (k := k) g) ≤ F.totalDegree := by
  rw [componentCoefficientField_finrank_eq_components m F hF g hg,
    ← component_count_mul_degree m F hF g hg]
  exact Nat.le_mul_of_pos_right _ (irreducible_component_totalDegree_pos g hg.1)

/-- Every actual normalized factor of a nonzero integral polynomial over an
algebraic closure has scaled integral coefficients. The cofactor is produced
by divisibility, then normalized; no integral-coefficient premise is assumed. -/
theorem actual_component_coeff_isIntegral {σ K : Type*} [Field K] [CharZero K]
    (m : MonomialOrder σ) (F : MvPolynomial σ ℤ) (hF : F ≠ 0)
    (g : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (Int.castRingHom K) F)) :
    ∀ s, IsIntegral ℤ (((m.leadingCoeff F : ℤ) : K) * g.coeff s) := by
  let f := MvPolynomial.map (Int.castRingHom K) F
  have hf : f ≠ 0 := fun h => hF (MvPolynomial.map_injective (Int.castRingHom K)
    Int.cast_injective (by simpa using h))
  obtain ⟨h, he⟩ := hg.2.2
  have hh : h ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hf he
  let h' := monomialNormalize m h
  have hhm : m.Monic h' := monomialNormalize_monic m h hh
  have hlh : m.leadingCoeff h ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hh
  change f = g * h at he
  have hlead : m.leadingCoeff f = m.leadingCoeff h := by
    rw [he, m.leadingCoeff_mul, hg.2.1.leadingCoeff_eq_one, one_mul]
  have hlF : (((m.leadingCoeff F : ℤ) : K)) = m.leadingCoeff f :=
    (monomialLeadingCoeff_map m (Int.castRingHom K) Int.cast_injective F).symm
  have hprod : f = MvPolynomial.C ((m.leadingCoeff F : ℤ) : K) * g * h' := by
    rw [hlF, hlead, mul_assoc, mul_comm g h', ← mul_assoc]
    change f = MvPolynomial.C (m.leadingCoeff h) *
      (MvPolynomial.C (m.leadingCoeff h)⁻¹ * h) * g
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlh, map_one, one_mul, mul_comm]
    exact he
  apply normalizedFactor_coeff_isIntegral f g h' (m.leadingCoeff F) hprod
  · intro s
    rw [MvPolynomial.coeff_map]
    exact isIntegral_intCast _
  · exact ⟨m.degree g, hg.2.1.coeff_degree⟩
  · exact ⟨m.degree h', hhm.coeff_degree⟩

/-- The scaled actual coefficients are integral already inside their true
coefficient field. -/
theorem actual_component_coefficientField_integral {σ K : Type*} [Field K] [CharZero K]
    (m : MonomialOrder σ) (F : MvPolynomial σ ℤ) (hF : F ≠ 0)
    (g : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (Int.castRingHom K) F)) :
    ∀ s, IsIntegral ℤ (((m.leadingCoeff F : ℤ) : componentCoefficientField (k := ℚ) g) *
      (coefficientFieldPolynomial (k := ℚ) g).coeff s) := by
  intro s
  apply (isIntegral_algHom_iff ((componentCoefficientField (k := ℚ) g).val.restrictScalars ℤ)
    (componentCoefficientField (k := ℚ) g).val.injective).mp
  have he := congrArg (fun p : MvPolynomial σ K => p.coeff s)
    (coefficientFieldPolynomial_map (k := ℚ) g)
  rw [MvPolynomial.coeff_map] at he
  simp only [map_mul, map_intCast]
  change IsIntegral ℤ (((m.leadingCoeff F : ℤ) : K) *
    (componentCoefficientField (k := ℚ) g).subtype ((coefficientFieldPolynomial (k := ℚ) g).coeff s))
  rw [he]
  exact actual_component_coeff_isIntegral m F hF g hg s

end Hilbert326.Revised
