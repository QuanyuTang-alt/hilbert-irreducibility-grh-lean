module

public import Hilbert326.PrimeTentBridge
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PowerIndex
public import Hilbert326.DedekindRieszTransfer

/-! Compare the two finite prime-power carriers before transferring the
Tau Ceti Riesz estimate to the coefficients of the specialization proof. -/

public noncomputable section

open Finset IsDedekindDomain NumberField TauCeti
open IsDedekindDomain.HeightOneSpectrum TauCeti.LFunctions
open scoped NumberField

namespace Hilbert326TauCeti

open Hilbert326 Hilbert326.Revised

variable (K : Type) [Field K] [NumberField K]

private lemma exponent_le_two_pow (j : ℕ) : j ≤ 2^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ)^j := by positivity
    omega

theorem tauCetiPrimePsi_natCast_eq (N : ℕ) :
    primePsi K Set.univ (N : ℝ) = numberFieldPsi K N := by
  classical
  by_cases hn : N = 0
  · subst N
    simp [primePsi_eq_sum_range, numberFieldPsi, Nat.primesLE_eq_filter_range,
      Finset.filter_singleton, Nat.not_prime_zero]
  have hn₀ := Nat.pos_of_ne_zero hn
  let T := ((primeIdealsUpTo K N) ×ˢ (Icc 1 N)).filter
    (fun z : Ideal (𝓞 K) × ℕ => z.1.absNorm^z.2 ≤ N)
  have hsum : (∑ z ∈ T, Real.log (z.1.absNorm : ℝ)) = numberFieldPsi K N := by
    rw [numberFieldPsi_eq_explicitSum K hn₀]
    simp only [T, Finset.sum_filter, Finset.sum_product]
  rw [← hsum, primePsi_apply]
  simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ]
  let pair (I : IdealPrimePower K) : Ideal (𝓞 K) × ℕ :=
    ((primePowerBase I).asIdeal, primePowerExponent I)
  refine Finset.sum_bij (fun I _ => pair I) ?_ ?_ ?_ ?_
  · intro I hI
    let P := primePowerBase I
    let j := primePowerExponent I
    have hj : 1 ≤ j := primePowerExponent_pos I
    have hpow : P.asIdeal.absNorm ^ j ≤ N := by
      exact_mod_cast (mem_primePowersLE_iff.mp hI)
    have hq : 2 ≤ P.asIdeal.absNorm := by
      exact_mod_cast two_le_absNorm_asIdeal_real P
    have hQ : P.asIdeal ∈ primeIdealsUpTo K N :=
      mem_primeIdealsUpTo.mpr ⟨P.isPrime, P.ne_bot, (by
        have H : P.asIdeal.absNorm^1 ≤ P.asIdeal.absNorm^j :=
          pow_le_pow_right' (by omega) hj
        simpa using H.trans hpow)⟩
    have hjN : j ≤ N := (exponent_le_two_pow j).trans
      ((Nat.pow_le_pow_left hq j).trans hpow)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hQ, Finset.mem_Icc.mpr ⟨hj, hjN⟩⟩, hpow⟩
  · intro I _ J _ he
    have hQ : (primePowerBase I).asIdeal = (primePowerBase J).asIdeal := congrArg Prod.fst he
    have hj : primePowerExponent I = primePowerExponent J := congrArg Prod.snd he
    apply Subtype.ext
    apply Subtype.ext
    change (I : Ideal (𝓞 K)) = (J : Ideal (𝓞 K))
    calc
      _ = (primePowerBase I).asIdeal ^ primePowerExponent I :=
        (primePowerBase_pow_primePowerExponent I).symm
      _ = (primePowerBase J).asIdeal ^ primePowerExponent J := by rw [hQ, hj]
      _ = _ := primePowerBase_pow_primePowerExponent J
  · intro z hz
    obtain ⟨hmem, hbound⟩ := Finset.mem_filter.mp hz
    obtain ⟨hQ, hj⟩ := Finset.mem_product.mp hmem
    obtain ⟨hprime, hbot, _⟩ := mem_primeIdealsUpTo.mp hQ
    let P : HeightOneSpectrum (𝓞 K) := ⟨z.1, hprime, hbot⟩
    let I := P.idealPrimePowerOf (z.2-1)
    have hj₁ := (Finset.mem_Icc.mp hj).1
    have hj' : z.2-1+1 = z.2 := Nat.sub_add_cancel hj₁
    refine ⟨I, mem_primePowersLE_iff.mpr ?_, ?_⟩
    · simpa only [I, primePowerBase_idealPrimePowerOf, primePowerExponent_idealPrimePowerOf,
        hj', P, ← Nat.cast_pow] using (show ((z.1.absNorm^z.2 : ℕ) : ℝ) ≤ N by exact_mod_cast hbound)
    · simp only [I, pair, primePowerBase_idealPrimePowerOf, primePowerExponent_idealPrimePowerOf,
        P, hj', Prod.mk.eta]
  · intro I _
    rw [primePowerWeight_eq_vonMangoldt_re,
      IdealArithmeticFunction.vonMangoldt_apply_of_eq_prime_pow (prime_primePowerBase I)
        (primePowerExponent_pos I) (primePowerBase_pow_primePowerExponent I), Complex.ofReal_re]

/-- The equality of inclusive sums identifies each exact norm coefficient. -/
theorem tauCetiCoeff_eq_numberFieldPsiCoefficient (j : ℕ) :
    dedekindCoeff K j = numberFieldPsiCoefficient K j := by
  cases j with
  | zero => simp [dedekindCoeff_zero, numberFieldPsiCoefficient]
  | succ n =>
    have h : primePsi K Set.univ ((n+1 : ℕ) : ℝ) - primePsi K Set.univ (n : ℝ) =
        dedekindCoeff K (n+1) := by
      rw [primePsi_natCast_eq_sum_range, primePsi_natCast_eq_sum_range, Finset.sum_range_succ]
      simp [dedekindCoeff]
    rw [tauCetiPrimePsi_natCast_eq K, tauCetiPrimePsi_natCast_eq K] at h
    simpa [numberFieldPsiCoefficient] using h.symm

/-- The analytic tent estimate in the exact coefficient normalization
consumed by the specialization proof. -/
theorem exists_uniform_numberFieldPsi_tent_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : Type) [Field K] [NumberField K],
      (∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC K s = 0 → s.re = 1/2) →
      ∀ x ≥ (3 : ℝ),
        |Hilbert326.dyadicTentCoefficientSum (numberFieldPsiCoefficient K) x -
          x*Hilbert326.dyadicTentMainConstant| ≤
          A*(Real.log |(discr K : ℝ)| + Module.finrank ℚ K)*Real.sqrt x := by
  obtain ⟨A, hA, hT⟩ := exists_uniform_tauCetiTent_bound
  refine ⟨A, hA, fun K _ _ hGRH x hx => ?_⟩
  simpa only [funext (tauCetiCoeff_eq_numberFieldPsiCoefficient K)] using hT K hGRH x hx

/-- Supply the continued zeta from Tau Ceti to the manuscript's GRH premise. -/
theorem exists_uniform_numberFieldPsi_tent_bound_of_GRH :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : Type) [Field K] [NumberField K],
      (∀ (Z : ℂ → ℂ), Hilbert326.IsDedekindZeta K Z → ∀ s : ℂ,
        0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2) →
      ∀ x ≥ (3 : ℝ),
        |Hilbert326.dyadicTentCoefficientSum (numberFieldPsiCoefficient K) x -
          x*Hilbert326.dyadicTentMainConstant| ≤
          A*(Real.log |(discr K : ℝ)| + Module.finrank ℚ K)*Real.sqrt x := by
  obtain ⟨A, hA, hT⟩ := exists_uniform_numberFieldPsi_tent_bound
  refine ⟨A, hA, fun K _ _ hGRH x hx => hT K ?_ x hx⟩
  have hζ : Hilbert326.IsDedekindZeta K (TauCeti.LFunctions.dedekindZetaC K) := by
    constructor
    · intro s hs
      exact (TauCeti.LFunctions.analyticAt_dedekindZetaC K (by simpa using hs)).differentiableAt.differentiableWithinAt
    · exact fun s hs => TauCeti.LFunctions.dedekindZetaC_eq_dedekindZeta K hs
  exact hGRH _ hζ

end Hilbert326TauCeti
