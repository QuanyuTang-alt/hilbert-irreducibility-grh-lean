module

public import Hilbert326.PrimitiveFieldDiscriminant
public import Hilbert326.BadPrimeWeight

/-! Evaluation and norm budgets for the integral polynomial forms used in
controlling geometric reduction. Existence of Noether forms is not asserted. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Finset NumberField Module

/-- The coefficient l1 norm of an integral multivariate form. -/
def formCoeffSum {n : ℕ} (Φ : MvPolynomial (Fin n) ℤ) : ℝ :=
  ∑ s ∈ Φ.support, |(Φ.coeff s : ℝ)|

/-- Integral coefficient forms evaluated at integral elements remain integral. -/
theorem integralForm_eval_isIntegral (K : Type) [Field K] [NumberField K]
    {n : ℕ} (Φ : MvPolynomial (Fin n) ℤ) (u : Fin n → K)
    (hu : ∀ j, IsIntegral ℤ (u j)) :
    IsIntegral ℤ (Φ.eval₂ (Int.castRingHom K) u) := by
  rw [MvPolynomial.eval₂_eq']
  apply IsIntegral.sum
  intro s _
  apply IsIntegral.mul (isIntegral_intCast _)
  exact IsIntegral.prod _ (fun j _ => (hu j).pow _)

/-- Evaluation of an integral form at a bounded complex tuple has the exact
coefficient-sum and total-degree upper bound. -/
theorem integralForm_eval_norm_le {n : ℕ} (Φ : MvPolynomial (Fin n) ℤ)
    (u : Fin n → ℂ) (H : ℝ) (hH : 1 ≤ H) (hu : ∀ j, ‖u j‖ ≤ H) :
    ‖Φ.eval₂ (Int.castRingHom ℂ) u‖ ≤ formCoeffSum Φ * H^Φ.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq']
  calc
    _ ≤ ∑ s ∈ Φ.support, ‖(Φ.coeff s : ℂ) * ∏ j : Fin n, u j ^ s j‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ Φ.support, |(Φ.coeff s : ℝ)| * H^Φ.totalDegree := by
      apply Finset.sum_le_sum
      intro s hs
      rw [norm_mul, Complex.norm_intCast, norm_prod]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ∏ j : Fin n, H^s j := by
          apply Finset.prod_le_prod₀
          · intro j _; positivity
          · intro j _; rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hu j) _
        _ = H^(s.sum fun _ e => e) := by
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          exact (Finsupp.sum_fintype s (fun (_ : Fin n) e => e) (fun _ => rfl)).symm
        _ ≤ _ := pow_le_pow_right₀ hH (MvPolynomial.le_totalDegree hs)
    _ = _ := by rw [← Finset.sum_mul]; rfl

/-- Every conjugate of the evaluated integral form satisfies the same bound. -/
theorem integralForm_eval_conjugate_bound (K : Type) [Field K] [NumberField K]
    {n : ℕ} (Φ : MvPolynomial (Fin n) ℤ) (u : Fin n → K)
    (H : ℝ) (hH : 1 ≤ H) (hu : ∀ (σ : K →ₐ[ℚ] ℂ) j, ‖σ (u j)‖ ≤ H)
    (σ : K →ₐ[ℚ] ℂ) :
    ‖σ (Φ.eval₂ (Int.castRingHom K) u)‖ ≤ formCoeffSum Φ * H^Φ.totalDegree := by
  have he : σ (Φ.eval₂ (Int.castRingHom K) u) =
      Φ.eval₂ (Int.castRingHom ℂ) (fun j => σ (u j)) := by
    rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
    simp only [map_sum, map_mul, map_prod, map_pow]
    apply Finset.sum_congr rfl
    intro s _
    change σ (Φ.coeff s : K) * _ = (Φ.coeff s : ℂ) * _
    rw [map_intCast]
  rw [he]
  exact integralForm_eval_norm_le Φ _ H hH (hu σ)

/-- The field norm is bounded by the product of the bounds on all conjugates. -/
theorem fieldNorm_abs_le_pow (K : Type) [Field K] [NumberField K]
    (η : K) (B : ℝ) (hB : 0 ≤ B) (hη : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ η‖ ≤ B) :
    |(Algebra.norm ℚ η : ℝ)| ≤ B^(Module.finrank ℚ K) := by
  have h := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ η)
  have he : |(Algebra.norm ℚ η : ℝ)| = ∏ σ : K →ₐ[ℚ] ℂ, ‖σ η‖ := by
    simpa only [eq_ratCast, Complex.norm_ratCast, norm_prod] using h
  rw [he, ← AlgHom.card ℚ K ℂ, ← Finset.card_univ]
  calc
    (∏ σ : K →ₐ[ℚ] ℂ, ‖σ η‖) ≤ ∏ _σ : K →ₐ[ℚ] ℂ, B :=
      Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) (fun σ _ => hη σ)
    _ = _ := by simp

/-- An evaluated integral form has an actual nonzero integral field norm, whose
logarithm is bounded using its l1 norm and total degree. -/
theorem integralForm_norm_budget (K : Type) [Field K] [NumberField K]
    {n : ℕ} (Φ : MvPolynomial (Fin n) ℤ) (u : Fin n → K)
    (hint : ∀ j, IsIntegral ℤ (u j)) (H : ℝ) (hH : 1 ≤ H)
    (hu : ∀ (σ : K →ₐ[ℚ] ℂ) j, ‖σ (u j)‖ ≤ H)
    (hη : Φ.eval₂ (Int.castRingHom K) u ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧ (N : ℚ) = Algebra.norm ℚ (Φ.eval₂ (Int.castRingHom K) u) ∧
      Real.log |(N : ℝ)| ≤ (Module.finrank ℚ K : ℝ) *
        Real.log (formCoeffSum Φ * H^Φ.totalDegree) := by
  let η := Φ.eval₂ (Int.castRingHom K) u
  have hi : IsIntegral ℤ η := integralForm_eval_isIntegral K Φ u hint
  have hnormint : IsIntegral ℤ (Algebra.norm ℚ η) := Algebra.isIntegral_norm ℚ hi
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (N : ℚ) = Algebra.norm ℚ η :=
    IsIntegrallyClosed.isIntegral_iff.mp hnormint
  have hn : N ≠ 0 := by
    intro h
    have hn0 : Algebra.norm ℚ η ≠ 0 := Algebra.norm_ne_zero_iff.mpr hη
    exact hn0 (by simpa [h] using hN.symm)
  refine ⟨N, hn, hN, ?_⟩
  let B := formCoeffSum Φ * H^Φ.totalDegree
  have hB : 0 ≤ B := mul_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
  have hb := fieldNorm_abs_le_pow K η B hB (fun σ => integralForm_eval_conjugate_bound K Φ u H hH hu σ)
  have he : |(N : ℝ)| = |(Algebra.norm ℚ η : ℝ)| := by exact_mod_cast congrArg abs hN
  have hNpos : 0 < |(N : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
  have hlog := Real.log_le_log hNpos (he ▸ hb)
  rw [Real.log_pow] at hlog
  exact hlog

/-- The evaluated form has a nonzero coefficient l1 norm, so the logarithmic
bound separates into the form-size and degree-height terms. -/
theorem integralForm_norm_and_prime_budget (K : Type) [Field K] [NumberField K]
    {n : ℕ} (Φ : MvPolynomial (Fin n) ℤ) (u : Fin n → K)
    (hint : ∀ j, IsIntegral ℤ (u j)) (H : ℝ) (hH : 1 ≤ H)
    (hu : ∀ (σ : K →ₐ[ℚ] ℂ) j, ‖σ (u j)‖ ≤ H)
    (hη : Φ.eval₂ (Int.castRingHom K) u ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧ (N : ℚ) = Algebra.norm ℚ (Φ.eval₂ (Int.castRingHom K) u) ∧
      Real.log |(N : ℝ)| ≤ (Module.finrank ℚ K : ℝ) *
        (Real.log (formCoeffSum Φ) + (Φ.totalDegree : ℝ) * Real.log H) ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p : ℤ) ∣ N) →
        (∑ p ∈ S, Real.log (p : ℝ)) ≤ (Module.finrank ℚ K : ℝ) *
          (Real.log (formCoeffSum Φ) + (Φ.totalDegree : ℝ) * Real.log H) := by
  classical
  obtain ⟨N, hn, he, hbound⟩ := integralForm_norm_budget K Φ u hint H hH hu hη
  have hΦ : Φ ≠ 0 := by
    intro hzero
    apply hη
    rw [hzero, MvPolynomial.eval₂_zero]
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hΦ
  have hcoeff : Φ.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have hsum : 0 < formCoeffSum Φ := by
    apply Finset.sum_pos'
    · intro _ _; exact abs_nonneg _
    · exact ⟨s, hs, abs_pos.mpr (by exact_mod_cast hcoeff)⟩
  rw [Real.log_mul hsum.ne' (pow_pos (by linarith : 0 < H) _).ne', Real.log_pow] at hbound
  refine ⟨N, hn, he, hbound, ?_⟩
  intro S hS
  have h := badPrimeLogWeight N hn S hS
  have hnorm : Real.log (N.natAbs : ℝ) = Real.log |(N : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  rw [hnorm] at h
  exact h.trans hbound

end Hilbert326.Revised
