module

public import Hilbert326.FormNormBudget
public import Hilbert326.ResidueHom
public import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! A nonzero rational norm protects every prime-field reduction of the
actual integral value. No effective Noether-form existence is assumed here. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open scoped NumberField

/-- If an algebraic integer vanishes in any prime-field residue map, its
actual rational field norm is divisible by that rational prime. -/
theorem residue_zero_dvd_fieldNorm (K : Type) [Field K] [NumberField K]
    (x : 𝓞 K) (p : ℕ) (hp : p.Prime) (ρ : 𝓞 K →+* ZMod p) (hx : ρ x = 0) :
    (p : ℤ) ∣ Algebra.norm ℤ x := by
  have hρ : Function.Surjective ρ := ZMod.ringHom_surjective ρ
  have hcard : (RingHom.ker ρ).absNorm = p := by
    rw [Ideal.absNorm_eq_natCard,
      Nat.card_congr (ρ.quotientKerEquivOfSurjective hρ).toEquiv, Nat.card_zmod]
  have H := Ideal.absNorm_dvd_norm_of_mem (I := RingHom.ker ρ) (RingHom.mem_ker.mpr hx)
  rw [hcard] at H
  exact H

/-- An actual nonzero integer equal to the rational norm prevents vanishing
in every prime-field reduction outside its rational prime divisors. -/
theorem fieldNorm_not_dvd_residue_ne_zero (K : Type) [Field K] [NumberField K]
    (x : 𝓞 K) (N : ℤ) (hN : (N : ℚ) = Algebra.norm ℚ (x : K))
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ N) (ρ : 𝓞 K →+* ZMod p) :
    ρ x ≠ 0 := by
  intro hx
  apply hbad
  have he : N = Algebra.norm ℤ x := by
    apply Int.cast_injective (α := ℚ)
    exact hN.trans (Algebra.coe_norm_int x).symm
  rw [he]
  exact residue_zero_dvd_fieldNorm K x p hp ρ hx

/-- Evaluate an actual integer coefficient form in the actual ring of integers. -/
def integralFormValue (K : Type) [Field K] [NumberField K] {n : ℕ}
    (Φ : MvPolynomial (Fin n) ℤ) (u : Fin n → K) (hu : ∀ j, IsIntegral ℤ (u j)) : 𝓞 K :=
  ⟨Φ.eval₂ (Int.castRingHom K) u,
    (mem_integralClosure_iff ℤ K).mpr (integralForm_eval_isIntegral K Φ u hu)⟩

/-- Reduction commutes with evaluating the actual form on the integral tuple. -/
theorem integralFormValue_residue (K : Type) [Field K] [NumberField K] {n : ℕ}
    (Φ : MvPolynomial (Fin n) ℤ) (u : Fin n → K) (hu : ∀ j, IsIntegral ℤ (u j))
    (R : Type*) [CommRing R] (ρ : 𝓞 K →+* R) :
    ρ (integralFormValue K Φ u hu) = Φ.eval₂ (Int.castRingHom R)
      (fun j => ρ (⟨u j, (mem_integralClosure_iff ℤ K).mpr (hu j)⟩ : 𝓞 K)) := by
  let v (j : Fin n) : 𝓞 K := ⟨u j, (mem_integralClosure_iff ℤ K).mpr (hu j)⟩
  have he : integralFormValue K Φ u hu = Φ.eval₂ (Int.castRingHom (𝓞 K)) v := by
    apply NumberField.RingOfIntegers.coe_injective
    change Φ.eval₂ (Int.castRingHom K) u =
      (algebraMap (𝓞 K) K) (Φ.eval₂ (Int.castRingHom (𝓞 K)) v)
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
  rw [he, MvPolynomial.eval₂_comp_left]
  have hc : ρ.comp (Int.castRingHom (𝓞 K)) = Int.castRingHom R := Subsingleton.elim _ _
  rw [hc]
  rfl

/-- A nonzero actual form value has one nonzero integer norm controlling both
its prime-divisor logarithmic weight and all prime-field reductions. -/
theorem integralForm_norm_reduction_budget (K : Type) [Field K] [NumberField K]
    {n : ℕ} (Φ : MvPolynomial (Fin n) ℤ) (u : Fin n → K)
    (hint : ∀ j, IsIntegral ℤ (u j)) (H : ℝ) (hH : 1 ≤ H)
    (hconj : ∀ (σ : K →ₐ[ℚ] ℂ) j, ‖σ (u j)‖ ≤ H)
    (hη : Φ.eval₂ (Int.castRingHom K) u ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧ (N : ℚ) = Algebra.norm ℚ (Φ.eval₂ (Int.castRingHom K) u) ∧
      Real.log |(N : ℝ)| ≤ (Module.finrank ℚ K : ℝ) *
        (Real.log (formCoeffSum Φ) + (Φ.totalDegree : ℝ)*Real.log H) ∧
      (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ N → ∀ ρ : 𝓞 K →+* ZMod p,
        Φ.eval₂ (Int.castRingHom (ZMod p))
          (fun j => ρ (⟨u j, (mem_integralClosure_iff ℤ K).mpr (hint j)⟩ : 𝓞 K)) ≠ 0) := by
  obtain ⟨N, hn, he, hb, hpr⟩ := integralForm_norm_and_prime_budget K Φ u hint H hH hconj hη
  refine ⟨N, hn, he, hb, ?_⟩
  intro p hp hbad ρ
  rw [← integralFormValue_residue K Φ u hint (ZMod p) ρ]
  exact fieldNorm_not_dvd_residue_ne_zero K (integralFormValue K Φ u hint) N he p hp hbad ρ

/-- Vanishing in any characteristic-p ring forces divisibility of the
integer norm, by the actual characteristic equation of multiplication. This
also covers residue extensions larger than the prime field. -/
theorem charP_residue_zero_dvd_fieldNorm (K : Type) [Field K] [NumberField K]
    (x : 𝓞 K) (p : ℕ) (R : Type*) [CommRing R] [CharP R p]
    (ρ : 𝓞 K →+* R) (hx : ρ x = 0) : (p : ℤ) ∣ Algebra.norm ℤ x := by
  let f := Algebra.lmul ℤ (𝓞 K) x
  have H := Algebra.aeval_self_charpoly_lmul (R := ℤ) x
  have H' := congrArg ρ H
  change ρ (f.charpoly.eval₂ (Int.castRingHom (𝓞 K)) x) = ρ 0 at H'
  rw [Polynomial.hom_eval₂, hx, map_zero] at H'
  have hc : ρ.comp (Int.castRingHom (𝓞 K)) = Int.castRingHom R := Subsingleton.elim _ _
  rw [hc, Polynomial.eval₂_at_zero] at H'
  have hn : Algebra.norm ℤ x = (-1 : ℤ) ^ Module.finrank ℤ (𝓞 K) * f.charpoly.coeff 0 := by
    rw [Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff]
  rw [hn]
  exact dvd_mul_of_dvd_right ((CharP.intCast_eq_zero_iff R p _).mp H') _

/-- Every characteristic-p reduction stays nonzero when p does not divide
an integer equal to the actual field norm. -/
theorem fieldNorm_not_dvd_charP_residue_ne_zero (K : Type) [Field K] [NumberField K]
    (x : 𝓞 K) (N : ℤ) (hN : (N : ℚ) = Algebra.norm ℚ (x : K))
    (p : ℕ) (hbad : ¬ (p : ℤ) ∣ N) (R : Type*) [CommRing R] [CharP R p]
    (ρ : 𝓞 K →+* R) : ρ x ≠ 0 := by
  intro hx
  apply hbad
  have he : N = Algebra.norm ℤ x :=
    Int.cast_injective (α := ℚ) (hN.trans (Algebra.coe_norm_int x).symm)
  rw [he]
  exact charP_residue_zero_dvd_fieldNorm K x p R ρ hx

/-- The actual form-value norm controls reduction in every characteristic-p
ring, including common residue extensions used for all conjugate factors. -/
theorem integralForm_norm_all_reductions_budget (K : Type) [Field K] [NumberField K]
    {n : ℕ} (Φ : MvPolynomial (Fin n) ℤ) (u : Fin n → K)
    (hint : ∀ j, IsIntegral ℤ (u j)) (H : ℝ) (hH : 1 ≤ H)
    (hconj : ∀ (σ : K →ₐ[ℚ] ℂ) j, ‖σ (u j)‖ ≤ H)
    (hη : Φ.eval₂ (Int.castRingHom K) u ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧ (N : ℚ) = Algebra.norm ℚ (Φ.eval₂ (Int.castRingHom K) u) ∧
      Real.log |(N : ℝ)| ≤ (Module.finrank ℚ K : ℝ) *
        (Real.log (formCoeffSum Φ) + (Φ.totalDegree : ℝ)*Real.log H) ∧
      (∀ p : ℕ, ¬ (p : ℤ) ∣ N → ∀ (R : Type) [CommRing R] [CharP R p],
        ∀ ρ : 𝓞 K →+* R, Φ.eval₂ (Int.castRingHom R)
          (fun j => ρ (⟨u j, (mem_integralClosure_iff ℤ K).mpr (hint j)⟩ : 𝓞 K)) ≠ 0) := by
  obtain ⟨N, hn, he, hb, _⟩ := integralForm_norm_and_prime_budget K Φ u hint H hH hconj hη
  refine ⟨N, hn, he, hb, ?_⟩
  intro p hbad R _ _ ρ
  rw [← integralFormValue_residue K Φ u hint R ρ]
  exact fieldNorm_not_dvd_charP_residue_ne_zero K (integralFormValue K Φ u hint) N he p hbad R ρ

end Hilbert326.Revised
