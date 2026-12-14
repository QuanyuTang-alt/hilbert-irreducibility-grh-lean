module

public import Hilbert326.FactorIntegrality

/-! Actual normalized irreducible components over a coefficient field. The
factorization is produced from unique factorization, not assumed. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Finset UniqueFactorizationMonoid

/-- Normalize a nonzero polynomial by its monomial-order leading coefficient. -/
def monomialNormalize {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (f : MvPolynomial σ K) : MvPolynomial σ K :=
  MvPolynomial.C (m.leadingCoeff f)⁻¹ * f

theorem monomialNormalize_monic {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (f : MvPolynomial σ K) (hf : f ≠ 0) : m.Monic (monomialNormalize m f) := by
  have hl : m.leadingCoeff f ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hf
  simp [monomialNormalize, MonomialOrder.Monic, hl]

theorem monomialNormalize_associated {σ K : Type*} [Field K] (m : MonomialOrder σ)
    (f : MvPolynomial σ K) (hf : f ≠ 0) : Associated (monomialNormalize m f) f := by
  have hl : m.leadingCoeff f ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hf
  let u : (MvPolynomial σ K)ˣ := (Units.mk0 (m.leadingCoeff f) hl).map MvPolynomial.C.toMonoidHom
  refine ⟨u, ?_⟩
  change (MvPolynomial.C (m.leadingCoeff f)⁻¹ * f) * MvPolynomial.C (m.leadingCoeff f) = f
  rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ hl, map_one, one_mul]

/-- Every nonzero polynomial over a field has a finite normalized irreducible
factorization with its actual leading coefficient as the scalar. Repetitions
are retained here; squarefreeness is a separate property. -/
theorem exists_normalized_components {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (f : MvPolynomial σ K) (hf : f ≠ 0) :
    ∃ r : ℕ, ∃ G : Fin r → MvPolynomial σ K,
      (∀ i, Irreducible (G i) ∧ m.Monic (G i)) ∧
      f = MvPolynomial.C (m.leadingCoeff f) * ∏ i : Fin r, G i := by
  classical
  letI : StrongNormalizationMonoid (MvPolynomial σ K) := UniqueFactorizationMonoid.strongNormalizationMonoid
  let l := (normalizedFactors f).toList
  let r := l.length
  let P (i : Fin r) := l.get i
  have hP (i : Fin r) : Irreducible (P i) := by
    exact irreducible_of_normalized_factor _ (by
      apply Multiset.mem_toList.mp
      exact List.get_mem l i)
  let G (i : Fin r) := monomialNormalize m (P i)
  have hG (i : Fin r) : Irreducible (G i) ∧ m.Monic (G i) := by
    exact ⟨(monomialNormalize_associated m (P i) (hP i).ne_zero).irreducible_iff.mpr (hP i),
      monomialNormalize_monic m (P i) (hP i).ne_zero⟩
  have hprodP : (∏ i : Fin r, P i) = (normalizedFactors f).prod := by
    rw [← List.prod_ofFn, List.ofFn_get]
    exact Multiset.prod_toList _
  have hprodAssoc : Associated (∏ i : Fin r, G i) f := by
    apply Associated.trans _ (hprodP ▸ prod_normalizedFactors hf)
    exact Associated.prod Finset.univ G P (fun i _ => monomialNormalize_associated m (P i) (hP i).ne_zero)
  obtain ⟨u, hu⟩ := hprodAssoc
  obtain ⟨c, hc, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hmon : m.Monic (∏ i : Fin r, G i) := MonomialOrder.Monic.prod (fun i _ => (hG i).2)
  have hlead : m.leadingCoeff f = c := by
    rw [← hu, huc, m.leadingCoeff_mul, hmon.leadingCoeff_eq_one, m.leadingCoeff_C, one_mul]
  refine ⟨r, G, hG, ?_⟩
  rw [hlead, ← huc, mul_comm]
  exact hu.symm

/-- Injective coefficient maps preserve the actual monomial leading term. -/
theorem monomialLeadingCoeff_map {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (m : MonomialOrder σ) (φ : R →+* S) (hφ : Function.Injective φ)
    (f : MvPolynomial σ R) :
    m.leadingCoeff (MvPolynomial.map φ f) = φ (m.leadingCoeff f) := by
  have hd : m.degree (MvPolynomial.map φ f) = m.degree f := by
    simp only [MonomialOrder.degree, MvPolynomial.support_map_of_injective f hφ]
  rw [MonomialOrder.leadingCoeff, hd, MvPolynomial.coeff_map]
  rfl

/-- For every actual nonzero integer polynomial, generate the normalized
irreducible components and prove their scaled coefficients integral. -/
theorem exists_integral_normalized_components {σ K : Type*} [Field K] [CharZero K]
    (m : MonomialOrder σ) (F : MvPolynomial σ ℤ) (hF : F ≠ 0) :
    ∃ r : ℕ, ∃ G : Fin r → MvPolynomial σ K,
      (∀ i, Irreducible (G i) ∧ m.Monic (G i)) ∧
      MvPolynomial.map (Int.castRingHom K) F =
        MvPolynomial.C ((m.leadingCoeff F : ℤ) : K) * ∏ i : Fin r, G i ∧
      (∀ i s, IsIntegral ℤ (((m.leadingCoeff F : ℤ) : K) * (G i).coeff s)) := by
  classical
  let φ := Int.castRingHom K
  have hφ : Function.Injective φ := Int.cast_injective
  have hmap : MvPolynomial.map φ F ≠ 0 := by
    exact fun h => hF ((MvPolynomial.map_injective φ hφ) (by simpa using h))
  obtain ⟨r, G, hG, hprod⟩ := exists_normalized_components m (MvPolynomial.map φ F) hmap
  rw [monomialLeadingCoeff_map m φ hφ] at hprod
  refine ⟨r, G, hG, hprod, ?_⟩
  intro i s
  exact normalizedFactorFamily_coeff_isIntegral F (m.leadingCoeff F) Finset.univ G m
    hprod (fun j _ => (hG j).2) i (Finset.mem_univ i) s

/-- Positive factor degrees are forced by irreducibility over a field. -/
theorem irreducible_component_totalDegree_pos {σ K : Type*} [Field K]
    (f : MvPolynomial σ K) (hf : Irreducible f) : 0 < f.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hd
  have hc := (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd)
  apply hf.not_isUnit
  rw [hc]
  apply IsUnit.map MvPolynomial.C
  exact isUnit_iff_ne_zero.mpr (fun h => hf.ne_zero (hc.trans (by rw [h, map_zero])))

/-- Total degree is exactly additive for a finite family of nonzero factors. -/
theorem component_product_totalDegree {σ K ι : Type*} [Field K]
    (S : Finset ι) (G : ι → MvPolynomial σ K) (hG : ∀ i ∈ S, G i ≠ 0) :
    (∏ i ∈ S, G i).totalDegree = ∑ i ∈ S, (G i).totalDegree := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      MvPolynomial.totalDegree_mul_of_isDomain (hG i (Finset.mem_insert_self i S))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => hG j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hG j (Finset.mem_insert_of_mem hj))]

/-- The actual factorization cannot have more components than total degree. -/
theorem normalized_components_card_le_totalDegree {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (f : MvPolynomial σ K) (hf : f ≠ 0)
    (r : ℕ) (G : Fin r → MvPolynomial σ K)
    (hG : ∀ i, Irreducible (G i))
    (hprod : f = MvPolynomial.C (m.leadingCoeff f) * ∏ i : Fin r, G i) :
    r ≤ f.totalDegree := by
  have hl : m.leadingCoeff f ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hf
  have hd : f.totalDegree = ∑ i : Fin r, (G i).totalDegree := by
    conv_lhs => rw [hprod]
    rw [MvPolynomial.totalDegree_mul_of_isDomain (by simpa using hl)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => (hG i).ne_zero)),
      MvPolynomial.totalDegree_C, zero_add,
      component_product_totalDegree Finset.univ G (fun i _ => (hG i).ne_zero)]
  rw [hd]
  calc
    r = ∑ _i : Fin r, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i _ => irreducible_component_totalDegree_pos (G i) (hG i))

/-- Monic representatives are unique in an associate class. -/
theorem normalized_component_eq_of_associated {σ K : Type*} [Field K]
    (m : MonomialOrder σ) (f g : MvPolynomial σ K)
    (hf : m.Monic f) (hg : m.Monic g) (h : Associated f g) : f = g := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hlead := congrArg (m.leadingCoeff) hu
  rw [huc, m.leadingCoeff_mul, hf.leadingCoeff_eq_one, hg.leadingCoeff_eq_one,
    m.leadingCoeff_C, one_mul] at hlead
  rw [huc, hlead, map_one, mul_one] at hu
  exact hu

end Hilbert326.Revised
