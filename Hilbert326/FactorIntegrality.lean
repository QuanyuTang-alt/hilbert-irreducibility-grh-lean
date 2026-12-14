module

public import Hilbert326.Statement

/-! Integral coefficients of normalized factors, proved through the actual
valuation subrings of the coefficient field and their residue fields. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Finset

/-- Divide a polynomial by a coefficient of maximal valuation. Its coefficients
then belong to the valuation ring and one coefficient is exactly one. -/
theorem valuation_normalize_polynomial {K : Type*} [Field K] {σ : Type*}
    (V : ValuationSubring K) (G : MvPolynomial σ K) (hG : G ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ ∃ g : MvPolynomial σ V,
      MvPolynomial.map V.subtype g = MvPolynomial.C b⁻¹ * G ∧
      ∃ i : σ →₀ ℕ, g.coeff i = 1 := by
  classical
  obtain ⟨i, hi, hmax⟩ := G.support.exists_max_image (fun i => V.valuation (G.coeff i))
    (MvPolynomial.support_nonempty.mpr hG)
  let b := G.coeff i
  have hb : b ≠ 0 := MvPolynomial.mem_support_iff.mp hi
  let Q := MvPolynomial.C b⁻¹ * G
  have hQ (s : σ →₀ ℕ) : Q.coeff s ∈ V := by
    change (MvPolynomial.C b⁻¹ * G).coeff s ∈ V
    rw [← V.valuation_le_one_iff, MvPolynomial.coeff_C_mul, Valuation.map_mul, map_inv₀]
    have hle : V.valuation (G.coeff s) ≤ V.valuation b := by
      by_cases hs : s ∈ G.support
      · exact hmax s hs
      · rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]
        exact zero_le
    have hvb : V.valuation b ≠ 0 := by simpa using hb
    exact (inv_mul_le_iff₀ (pos_iff_ne_zero.mpr hvb)).mpr (by simpa using hle)
  have hlift : Q ∈ Set.range (MvPolynomial.map V.subtype) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨s, hs, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨Q.coeff s, hQ s⟩, rfl⟩
  obtain ⟨g, hg⟩ := hlift
  refine ⟨b, hb, g, hg, i, ?_⟩
  apply Subtype.ext
  have he := congrArg (fun p : MvPolynomial σ K => p.coeff i) hg
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at he
  change (g.coeff i : K) = 1
  simpa [b, hb] using he

/-- If a polynomial has a unit coefficient then its reduction to the residue
field of the valuation ring is nonzero. -/
theorem valuation_polynomial_reduction_ne_zero {K : Type*} [Field K] {σ : Type*}
    (V : ValuationSubring K) (g : MvPolynomial σ V)
    (hg : ∃ i : σ →₀ ℕ, g.coeff i = 1) :
    MvPolynomial.map (IsLocalRing.residue V) g ≠ 0 := by
  obtain ⟨i, hi⟩ := hg
  intro h
  have he := congrArg (fun p : MvPolynomial σ (IsLocalRing.ResidueField V) => p.coeff i) h
  simpa [MvPolynomial.coeff_map, hi] using he

/-- A product of normalized polynomials over a valuation ring has a coefficient
whose valuation is one, because their residue polynomials are nonzero. -/
theorem valuation_normalized_product_unit_coefficient {K : Type*} [Field K] {σ : Type*}
    (V : ValuationSubring K) (g h : MvPolynomial σ V)
    (hg : ∃ i : σ →₀ ℕ, g.coeff i = 1) (hh : ∃ i : σ →₀ ℕ, h.coeff i = 1) :
    ∃ i : σ →₀ ℕ, V.valuation ((g*h).coeff i : K) = 1 := by
  classical
  have hprod : MvPolynomial.map (IsLocalRing.residue V) (g*h) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (valuation_polynomial_reduction_ne_zero V g hg)
      (valuation_polynomial_reduction_ne_zero V h hh)
  obtain ⟨i, hi⟩ := MvPolynomial.support_nonempty.mpr hprod
  have hc : IsLocalRing.residue V ((g*h).coeff i) ≠ 0 := by
    simpa only [MvPolynomial.coeff_map] using MvPolynomial.mem_support_iff.mp hi
  exact ⟨i, (V.valuation_eq_one_iff _).mp ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hc)⟩

/-- Over any valuation subring, multiplying a normalized factor by the
original scalar makes all its coefficients integral in that valuation ring. -/
theorem valuation_factor_coeff_mem {K : Type*} [Field K] {σ : Type*}
    (V : ValuationSubring K) (F G H : MvPolynomial σ K) (a : K)
    (hF : F = MvPolynomial.C a * G * H) (hcoeff : ∀ s, F.coeff s ∈ V)
    (hG : ∃ s, G.coeff s = 1) (hH : ∃ s, H.coeff s = 1) :
    ∀ s, (a * G.coeff s) ∈ V := by
  classical
  have hG0 : G ≠ 0 := by
    obtain ⟨s, hs⟩ := hG
    intro h; simp [h] at hs
  have hH0 : H ≠ 0 := by
    obtain ⟨s, hs⟩ := hH
    intro h; simp [h] at hs
  obtain ⟨b, hb, g, hg, hg1⟩ := valuation_normalize_polynomial V G hG0
  obtain ⟨c, hc, h, hh, hh1⟩ := valuation_normalize_polynomial V H hH0
  have hGs : G = MvPolynomial.C b * MvPolynomial.map V.subtype g := by
    rw [hg, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
  have hHs : H = MvPolynomial.C c * MvPolynomial.map V.subtype h := by
    rw [hh, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hF' : F = MvPolynomial.C (a*b*c) * MvPolynomial.map V.subtype (g*h) := by
    rw [hF, hGs, hHs, map_mul]
    simp only [map_mul]
    ring
  obtain ⟨i, hi⟩ := valuation_normalized_product_unit_coefficient V g h hg1 hh1
  have habc : V.valuation (a*b*c) ≤ 1 := by
    have hf := (V.valuation_le_one_iff _).mpr (hcoeff i)
    rw [hF', MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, Valuation.map_mul] at hf
    change V.valuation (a*b*c) * V.valuation ((g*h).coeff i : K) ≤ 1 at hf
    rw [hi, mul_one] at hf
    exact hf
  have hcInv : c⁻¹ ∈ V := by
    obtain ⟨j, hj⟩ := hH
    have he := congrArg (fun p : MvPolynomial σ K => p.coeff j) hh
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, hj, mul_one] at he
    exact he ▸ (h.coeff j).property
  have hab : a*b ∈ V := by
    have hm := V.toSubring.mul_mem ((V.valuation_le_one_iff _).mp habc) hcInv
    simpa [mul_assoc, hc] using hm
  intro s
  have he := congrArg (fun p : MvPolynomial σ K => p.coeff s) hg
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at he
  have hgs : b⁻¹ * G.coeff s ∈ V := he ▸ (g.coeff s).property
  have hm := V.toSubring.mul_mem hab hgs
  have heq : a*b*(b⁻¹*G.coeff s) = a*G.coeff s := by
    field_simp
  rw [heq] at hm
  exact hm

/-- For an integral polynomial and factors normalized to have a coefficient one,
the original scalar times either factor has algebraic integer coefficients. -/
theorem normalizedFactor_coeff_isIntegral {K : Type*} [Field K] {σ : Type*}
    (F G H : MvPolynomial σ K) (a : ℤ)
    (hF : F = MvPolynomial.C (a : K) * G * H)
    (hcoeff : ∀ s, IsIntegral ℤ (F.coeff s))
    (hG : ∃ s, G.coeff s = 1) (hH : ∃ s, H.coeff s = 1) :
    ∀ s, IsIntegral ℤ ((a : K) * G.coeff s) := by
  intro s
  rw [← mem_integralClosure_iff]
  change (a : K)*G.coeff s ∈ (integralClosure ℤ K).toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure ℤ K).toSubring), Subring.mem_iInf]
  intro V
  apply valuation_factor_coeff_mem V.1 F G H (a : K) hF _ hG hH s
  intro t
  apply V.2
  exact (mem_integralClosure_iff ℤ K).mpr (hcoeff t)

/-- Every factor in an actual integral factorization, normalized by any fixed
monomial order, becomes coefficientwise integral after multiplication by the
original integer scalar. -/
theorem normalizedFactorFamily_coeff_isIntegral {K : Type*} [Field K] {σ ι : Type*}
    (F : MvPolynomial σ ℤ) (a : ℤ) (S : Finset ι) (G : ι → MvPolynomial σ K)
    (m : MonomialOrder σ)
    (hF : MvPolynomial.map (Int.castRingHom K) F = MvPolynomial.C (a : K) * ∏ i ∈ S, G i)
    (hmon : ∀ i ∈ S, m.Monic (G i)) :
    ∀ i ∈ S, ∀ s, IsIntegral ℤ ((a : K) * (G i).coeff s) := by
  classical
  intro i hi
  let H := ∏ j ∈ S.erase i, G j
  have hH : m.Monic H := MonomialOrder.Monic.prod (fun j hj =>
    hmon j (Finset.mem_of_mem_erase hj))
  have hprod : MvPolynomial.map (Int.castRingHom K) F = MvPolynomial.C (a : K) * G i * H := by
    rw [hF, ← Finset.mul_prod_erase S G hi]
    exact mul_assoc _ _ _ |>.symm
  apply normalizedFactor_coeff_isIntegral _ (G i) H a hprod
  · intro s
    rw [MvPolynomial.coeff_map]
    exact isIntegral_intCast _
  · exact ⟨m.degree (G i), (hmon i hi).coeff_degree⟩
  · exact ⟨m.degree H, hH.coeff_degree⟩

end Hilbert326.Revised
