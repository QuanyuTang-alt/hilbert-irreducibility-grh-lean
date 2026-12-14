module

public import Hilbert326.ComponentResidue
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-! Actual normalized component reductions retain their leading monomial.
The total-degree-one case is absolutely irreducible without Noether forms. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial
open scoped MonomialOrder NumberField

/-- Any coefficient map retaining the actual leading coefficient retains
its actual leading monomial; injectivity of the map is not assumed. -/
theorem monomialDegree_map_of_leadingCoeff_ne_zero {σ R S : Type*}
    [CommSemiring R] [CommSemiring S] (m : MonomialOrder σ) (φ : R →+* S)
    (f : MvPolynomial σ R) (h : φ (m.leadingCoeff f) ≠ 0) :
    m.degree (MvPolynomial.map φ f) = m.degree f := by
  apply m.toSyn.injective
  apply le_antisymm
  · apply m.degree_le_iff.mpr
    intro s hs
    exact m.le_degree (MvPolynomial.support_map_subset φ f hs)
  · apply m.le_degree
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    exact h

/-- With the actual leading coefficient retained, its value is mapped exactly. -/
theorem monomialLeadingCoeff_map_of_ne_zero {σ R S : Type*}
    [CommSemiring R] [CommSemiring S] (m : MonomialOrder σ) (φ : R →+* S)
    (f : MvPolynomial σ R) (h : φ (m.leadingCoeff f) ≠ 0) :
    m.leadingCoeff (MvPolynomial.map φ f) = φ (m.leadingCoeff f) := by
  rw [MonomialOrder.leadingCoeff, monomialDegree_map_of_leadingCoeff_ne_zero m φ f h,
    MvPolynomial.coeff_map]
  rfl

/-- A monic coefficient polynomial remains monic under any nontrivial
coefficient map, including reduction to a residue field. -/
theorem monomialMonic_map {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Nontrivial S]
    (m : MonomialOrder σ) (φ : R →+* S) (f : MvPolynomial σ R) (hf : m.Monic f) :
    m.Monic (MvPolynomial.map φ f) := by
  change m.leadingCoeff _ = 1
  rw [monomialLeadingCoeff_map_of_ne_zero m φ f (by rw [hf.leadingCoeff_eq_one, map_one]; exact one_ne_zero),
    hf.leadingCoeff_eq_one, map_one]

/-- The integral scaled polynomial has the same actual support and monomial
leading coefficient a as its normalized number-field polynomial. -/
theorem integralScaledPolynomial_leadingCoeff {σ : Type*} (K : Type) [Field K] [NumberField K]
    (m : MonomialOrder σ) (q : MvPolynomial σ K) (hq : m.Monic q)
    (a : ℤ) (ha : a ≠ 0) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s)) :
    m.degree (integralScaledPolynomial K q a hint) = m.degree q ∧
      m.leadingCoeff (integralScaledPolynomial K q a hint) = (a : 𝓞 K) := by
  let f := integralScaledPolynomial K q a hint
  have hs : f.support = q.support := by
    ext s
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff]
    have hc := integralScaledPolynomial_coeff K q a hint s
    have he : (f.coeff s : K) = (a : K)*q.coeff s := congrArg (fun x : 𝓞 K => (x : K)) hc
    have hzero : f.coeff s = 0 ↔ (f.coeff s : K) = 0 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact NumberField.RingOfIntegers.coe_injective (h.trans (by simp))
    constructor
    · intro h hq0
      apply h
      apply hzero.mpr
      rw [he, hq0, mul_zero]
    · intro h hf0
      apply h
      have H := hzero.mp hf0
      rw [he] at H
      exact (mul_eq_zero.mp H).resolve_left (Int.cast_ne_zero.mpr ha)
  have hd : m.degree f = m.degree q := by simp only [MonomialOrder.degree, hs]
  refine ⟨hd, ?_⟩
  apply NumberField.RingOfIntegers.coe_injective
  change (f.coeff (m.degree f) : K) = (a : K)
  rw [hd, show (f.coeff (m.degree q) : K) = (a : K)*q.coeff (m.degree q) from
    congrArg (fun x : 𝓞 K => (x : K)) (integralScaledPolynomial_coeff K q a hint (m.degree q)),
    hq.coeff_degree, mul_one]

/-- Every actual normalized residue polynomial is nonzero and has the
same monomial leading term when the original scalar is invertible modulo p. -/
theorem componentResiduePolynomial_monic {σ : Type*} (K : Type) [Field K] [NumberField K]
    (m : MonomialOrder σ) (q : MvPolynomial σ K) (hq : m.Monic q)
    (a : ℤ) (ha : a ≠ 0) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (k : Type*) [Field k] (ρ : 𝓞 K →+* k) (hak : (a : k) ≠ 0) :
    m.degree (componentResiduePolynomial K q a hint k ρ) = m.degree q ∧
      m.Monic (componentResiduePolynomial K q a hint k ρ) := by
  let f := integralScaledPolynomial K q a hint
  have hf := integralScaledPolynomial_leadingCoeff K m q hq a ha hint
  have hlead : ρ (m.leadingCoeff f) = (a : k) := by rw [hf.2, map_intCast]
  have hnon : ρ (m.leadingCoeff f) ≠ 0 := hlead ▸ hak
  have hd := monomialDegree_map_of_leadingCoeff_ne_zero m ρ f hnon
  have hc := monomialLeadingCoeff_map_of_ne_zero m ρ f hnon
  rw [hlead] at hc
  have hres : m.leadingCoeff (componentResiduePolynomial K q a hint k ρ) = 1 := by
    rw [componentResiduePolynomial, m.leadingCoeff_mul, m.leadingCoeff_C, hc, inv_mul_cancel₀ hak]
  refine ⟨?_, hres⟩
  have hmap : MvPolynomial.map ρ f ≠ 0 := m.leadingCoeff_ne_zero_iff.mp (hc ▸ hak)
  rw [componentResiduePolynomial, m.degree_mul (by simpa using inv_ne_zero hak)
      hmap, m.degree_C, zero_add, hd, hf.1]

/-- Degree-one polynomials remain irreducible after every field extension;
this is the actual absolute irreducibility statement for the linear case. -/
theorem linear_polynomial_absolutely_irreducible {σ k : Type*} [Field k]
    (q : MvPolynomial σ k) (hq : q.totalDegree = 1)
    (K : Type*) [Field K] [Algebra k K] :
    Irreducible (MvPolynomial.map (algebraMap k K) q) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one
  · simpa only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective q
      (algebraMap k K).injective] using hq
  · intro a ha
    have hnon : MvPolynomial.map (algebraMap k K) q ≠ 0 := by
      intro hz
      have hq0 := MvPolynomial.map_injective (algebraMap k K) (algebraMap k K).injective
        (show MvPolynomial.map (algebraMap k K) q = MvPolynomial.map (algebraMap k K) 0 by simpa using hz)
      simp [hq0] at hq
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hnon
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have hd := ha s
    rw [hz, zero_dvd_iff] at hd
    exact MvPolynomial.mem_support_iff.mp hs hd

/-- Every actual normalized residue polynomial has total degree no larger
than the actual component, without a degree-preserving reduction assumption. -/
theorem componentResiduePolynomial_totalDegree_le {σ : Type*} (K : Type) [Field K] [NumberField K]
    (q : MvPolynomial σ K) (a : ℤ) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (k : Type*) [Field k] (ρ : 𝓞 K →+* k) :
    (componentResiduePolynomial K q a hint k ρ).totalDegree ≤ q.totalDegree := by
  have hs : (integralScaledPolynomial K q a hint).support ⊆ q.support := by
    intro s hs
    by_contra hnot
    have hz : (integralScaledPolynomial K q a hint).coeff s = 0 := by
      apply NumberField.RingOfIntegers.coe_injective
      change ((integralScaledPolynomial K q a hint).coeff s : K) = 0
      rw [integralScaledPolynomial_coeff]
      change (a : K)*q.coeff s = 0
      rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]
    exact MvPolynomial.mem_support_iff.mp hs hz
  rw [componentResiduePolynomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hmap : (MvPolynomial.map ρ (integralScaledPolynomial K q a hint)).totalDegree ≤
      (integralScaledPolynomial K q a hint).totalDegree := by
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset ρ _)
  have hq : (integralScaledPolynomial K q a hint).totalDegree ≤ q.totalDegree := by
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono hs
  exact hmap.trans hq

/-- Actual degree-one normalized components retain degree one at every
prime where the original scalar stays invertible, with no Noether form. -/
theorem linear_componentResiduePolynomial_degree {σ : Type*} (K : Type) [Field K] [NumberField K]
    (m : MonomialOrder σ) (q : MvPolynomial σ K) (hq : m.Monic q) (hdeg : q.totalDegree = 1)
    (a : ℤ) (ha : a ≠ 0) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (k : Type*) [Field k] (ρ : 𝓞 K →+* k) (hak : (a : k) ≠ 0) :
    (componentResiduePolynomial K q a hint k ρ).totalDegree = 1 := by
  have H := componentResiduePolynomial_monic K m q hq a ha hint k ρ hak
  have hu := componentResiduePolynomial_totalDegree_le K q a hint k ρ
  rw [hdeg] at hu
  have hp : (componentResiduePolynomial K q a hint k ρ).totalDegree ≠ 0 := by
    intro hz
    have hd := m.degree_eq_zero_iff_totalDegree_eq_zero.mpr hz
    rw [H.1] at hd
    have hzero := m.degree_eq_zero_iff_totalDegree_eq_zero.mp hd
    omega
  omega

/-- The actual reduction of a linear normalized component is absolutely
irreducible over every extension of the residue field. -/
theorem linear_componentResiduePolynomial_absolute {σ : Type*} (K : Type) [Field K] [NumberField K]
    (m : MonomialOrder σ) (q : MvPolynomial σ K) (hq : m.Monic q) (hdeg : q.totalDegree = 1)
    (a : ℤ) (ha : a ≠ 0) (hint : ∀ s, IsIntegral ℤ ((a : K)*q.coeff s))
    (k : Type*) [Field k] (ρ : 𝓞 K →+* k) (hak : (a : k) ≠ 0)
    (E : Type*) [Field E] [Algebra k E] :
    Irreducible (MvPolynomial.map (algebraMap k E) (componentResiduePolynomial K q a hint k ρ)) :=
  linear_polynomial_absolutely_irreducible _
    (linear_componentResiduePolynomial_degree K m q hq hdeg a ha hint k ρ hak) E

/-- A genuine normalized factor is monic in its actual coefficient field,
and its monomial leading exponent there is the actual one in the ambient field. -/
theorem coefficientFieldPolynomial_monic_and_degree {σ k K : Type*}
    [Field k] [Field K] [Algebra k K] (m : MonomialOrder σ)
    (g : MvPolynomial σ K) (hg : m.Monic g) :
    m.Monic (coefficientFieldPolynomial (k := k) g) ∧
      m.degree (coefficientFieldPolynomial (k := k) g) = m.degree g := by
  let L := componentCoefficientField (k := k) g
  let q := coefficientFieldPolynomial (k := k) g
  have hs : q.support = g.support := by
    have H := MvPolynomial.support_map_of_injective q (f := L.subtype) L.subtype_injective
    rw [coefficientFieldPolynomial_map] at H
    exact H.symm
  have hd : m.degree q = m.degree g := by simp only [MonomialOrder.degree, hs]
  have H := monomialLeadingCoeff_map m L.subtype L.subtype_injective q
  rw [coefficientFieldPolynomial_map] at H
  refine ⟨?_, hd⟩
  change m.leadingCoeff q = 1
  apply L.subtype_injective
  change L.subtype (m.leadingCoeff q) = L.subtype 1
  rw [← H, hg.leadingCoeff_eq_one, map_one]

/-- Every actual normalized absolute component of a nonzero integral curve
has a nonzero monic normalized reduction with exactly its actual leading
monomial at all primes not dividing the actual leading scalar. -/
theorem actualComponentResiduePolynomial_monic (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F))
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ MonomialOrder.lex.leadingCoeff F)
    (k : Type*) [Field k] [CharP k p]
    (ρ : NumberField.RingOfIntegers (componentCoefficientField (k := ℚ) g) →+* k) :
    MonomialOrder.lex.Monic (actualComponentResiduePolynomial F hF g hg k ρ) ∧
      MonomialOrder.lex.degree (actualComponentResiduePolynomial F hF g hg k ρ) =
        MonomialOrder.lex.degree g ∧ actualComponentResiduePolynomial F hF g hg k ρ ≠ 0 := by
  let L := componentCoefficientField (k := ℚ) g
  let q := coefficientFieldPolynomial (k := ℚ) g
  let a := MonomialOrder.lex.leadingCoeff F
  have ha : a ≠ 0 := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hF
  have hak : (a : k) ≠ 0 := fun h => hbad ((CharP.intCast_eq_zero_iff k p a).mp h)
  have hq := coefficientFieldPolynomial_monic_and_degree (k := ℚ) MonomialOrder.lex g hg.2.1
  let hint := actual_component_coefficientField_integral MonomialOrder.lex F hF g hg
  have H := componentResiduePolynomial_monic L MonomialOrder.lex q hq.1 a ha hint k ρ hak
  refine ⟨H.2, H.1.trans hq.2, ?_⟩
  apply MonomialOrder.lex.leadingCoeff_ne_zero_iff.mp
  change MonomialOrder.lex.leadingCoeff (componentResiduePolynomial L q a hint k ρ) ≠ 0
  rw [H.2.leadingCoeff_eq_one]
  exact one_ne_zero

/-- A coefficient map retaining one actual top-total-degree coefficient
retains the entire actual total degree, without an injectivity premise. -/
theorem totalDegree_map_of_top_coeff_ne_zero {σ R S : Type*}
    [CommSemiring R] [CommSemiring S] (f : MvPolynomial σ R) (φ : R →+* S)
    (s : σ →₀ ℕ) (hs : s.sum (fun _ n => n) = f.totalDegree)
    (hc : φ (f.coeff s) ≠ 0) :
    (MvPolynomial.map φ f).totalDegree = f.totalDegree := by
  apply le_antisymm
  · unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset φ f)
  · rw [← hs]
    apply MvPolynomial.le_totalDegree
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
    exact hc

/-- Every nonzero actual curve has a nonzero integer top-degree coefficient
whose exclusion guarantees degree-preserving reduction in every residue field. -/
theorem exists_top_coefficient_degree_reduction (F : Hilbert326.Bivariate) (hF : F ≠ 0) :
    ∃ b : ℤ, b ≠ 0 ∧ b.natAbs ≤ Hilbert326.height F ∧
      ∀ (p : ℕ), ¬ (p : ℤ) ∣ b → ∀ (k : Type*) [Field k] [CharP k p],
        (MvPolynomial.map (Int.castRingHom k) F).totalDegree = F.totalDegree := by
  classical
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup F.support
    (MvPolynomial.support_nonempty.mpr hF) (fun s => s.sum (fun _ n => n))
  refine ⟨F.coeff s, MvPolynomial.mem_support_iff.mp hs, ?_, ?_⟩
  · unfold Hilbert326.height
    exact Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => (F.coeff m).natAbs) hs
  · intro p hp k _ _
    exact totalDegree_map_of_top_coeff_ne_zero F (Int.castRingHom k) s he.symm
      (fun h => hp ((CharP.intCast_eq_zero_iff k p (F.coeff s)).mp h))

end Hilbert326.Revised
