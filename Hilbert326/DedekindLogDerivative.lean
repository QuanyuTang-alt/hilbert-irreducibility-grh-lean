/- The cleared-completion product identity below adapts a proof from
`TauCeti.NumberTheory.LFunctions.DedekindZeta.Riesz.ExplicitFormula`.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
That proof is released under Apache 2.0. -/
module

public import TauCeti.Analysis.Complex.Hadamard.OrderOne
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.DedekindZeta
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Riesz.ExplicitFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Growth
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Nonvanishing

/-! A field-uniform real logarithmic-derivative budget for the Dedekind
Riesz zero series. This scratch development targets the Tau Ceti toolchain.
The product calculation for the cleared completion follows the local
calculation in Tau Ceti's Dedekind Riesz explicit formula. -/

@[expose] public noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace Set
open scoped Topology

namespace Hilbert326TauCeti

open TauCeti TauCeti.LFunctions

variable (K : Type*) [Field K] [NumberField K]

abbrev dedekindXi : ℂ → ℂ :=
  toMeromorphicNFOn (fun s : ℂ => s * (s - 1) * completedDedekindZeta K s) univ

abbrev dedekindXiZeros :=
  (MeromorphicOn.divisor (dedekindXi K) univ).support

theorem dedekindXi_one_sub (s : ℂ) : dedekindXi K (1-s) = dedekindXi K s := by
  by_cases h₀ : s = 0
  · subst s
    simpa only [sub_zero, dedekindXi] using
      (toMeromorphicNFOn_mul_completedDedekindZeta_one K).trans
        (toMeromorphicNFOn_mul_completedDedekindZeta_zero K).symm
  by_cases h₁ : s = 1
  · subst s
    simpa only [sub_self, dedekindXi] using
      (toMeromorphicNFOn_mul_completedDedekindZeta_zero K).trans
        (toMeromorphicNFOn_mul_completedDedekindZeta_one K).symm
  simp only [dedekindXi]
  rw [toMeromorphicNFOn_mul_completedDedekindZeta_eq K (sub_ne_zero.mpr (Ne.symm h₁))
      (by intro h; apply h₀; linear_combination -h),
    toMeromorphicNFOn_mul_completedDedekindZeta_eq K h₀ h₁,
    completedDedekindZeta_one_sub K]
  ring

theorem dedekindXi_ne_zero_zero : dedekindXi K 0 ≠ 0 := by
  have h : dedekindXi K 1 ≠ 0 :=
    toMeromorphicNFOn_mul_completedDedekindZeta_ne_zero_of_one_le_re K (s := 1) (by simp)
  have he : dedekindXi K 1 = dedekindXi K 0 := by
    simpa only [sub_zero] using dedekindXi_one_sub K 0
  exact he ▸ h

theorem logDeriv_dedekindXi_at_neg_one :
    logDeriv (dedekindXi K) (-1) = -logDeriv (dedekindXi K) 2 := by
  let g (z : ℂ) := 1-z
  have dg : HasDerivAt g (-1) (2 : ℂ) := by
    simpa only [g, id_eq] using
      HasDerivAt.const_sub (1 : ℂ) (hasDerivAt_id (2 : ℂ))
  have he : dedekindXi K ∘ g = dedekindXi K := funext (dedekindXi_one_sub K)
  have h := logDeriv_comp
    (f := dedekindXi K) (g := g) (x := 2)
    ((differentiable_toMeromorphicNFOn_mul_completedDedekindZeta K).differentiableAt)
    dg.differentiableAt
  rw [he, dg.deriv, show g 2 = -1 by norm_num [g], mul_neg, mul_one] at h
  linear_combination h

/-- The weight of each zero is the real part of the difference of two
logarithmic-derivative summands, at the points 2 and −1. -/
def dedekindDerivativeWeight (ρ : ℂ) : ℝ :=
  (((2 : ℂ)-ρ)⁻¹ - ((-1 : ℂ)-ρ)⁻¹).re

/-- Summability and the exact value of the total weighted zero mass. -/
theorem hasSum_dedekindXi_derivativeWeight :
    HasSum (fun ρ : dedekindXiZeros K =>
      ((MeromorphicOn.divisor (dedekindXi K) univ ρ).toNat : ℝ) *
        dedekindDerivativeWeight ρ) (2 * (logDeriv (dedekindXi K) 2).re) := by
  let f := dedekindXi K
  let T (z : ℂ) (ρ : dedekindXiZeros K) : ℂ :=
    ((MeromorphicOn.divisor f univ ρ).toNat : ℂ) * (1/(z-ρ) + 1/ρ)
  have hO : OrderLE f 1 := orderLE_toMeromorphicNFOn_mul_completedDedekindZeta K
  have hD : Differentiable ℂ f := differentiable_toMeromorphicNFOn_mul_completedDedekindZeta K
  have h₀ : f 0 ≠ 0 := dedekindXi_ne_zero_zero K
  have h₂ : f 2 ≠ 0 :=
    toMeromorphicNFOn_mul_completedDedekindZeta_ne_zero_of_one_le_re K (s := 2) (by norm_num)
  have hm₁ : f (-1) ≠ 0 := by
    change dedekindXi K (-1) ≠ 0
    rw [← show (1 : ℂ)-2 = -1 by norm_num, dedekindXi_one_sub K]
    exact h₂
  have hsum (z : ℂ) : Summable (T z) :=
    (hO.summable_norm_divisor_mul_one_div_sub_add_one_div hD (by norm_num) z).of_norm
  have hs := (hsum 2).hasSum.sub (hsum (-1)).hasSum
  have ht : ((∑' i, T 2 i) - ∑' i, T (-1) i) = logDeriv f 2 - logDeriv f (-1) := by
    rw [hO.logDeriv_eq_add_tsum hD h₀ h₂, hO.logDeriv_eq_add_tsum hD h₀ hm₁]
    simp only [T] <;> ring
  rw [ht] at hs
  have hR := Complex.reCLM.hasSum hs
  have hval : Complex.reCLM (logDeriv f 2 - logDeriv f (-1)) =
      2 * (logDeriv f 2).re := by
    rw [Complex.reCLM_apply]
    change Complex.re (logDeriv (dedekindXi K) 2 - logDeriv (dedekindXi K) (-1)) = _
    rw [logDeriv_dedekindXi_at_neg_one K, Complex.sub_re, Complex.neg_re]
    ring
  rw [hval] at hR
  convert hR using 1
  funext i
  dsimp only [T, dedekindDerivativeWeight]
  rw [← mul_sub, add_sub_add_right_eq_sub, ← Complex.ofReal_natCast, Complex.reCLM_apply,
    Complex.re_ofReal_mul, one_div, one_div]

/-- A continuation satisfying GRH puts every zero of the cleared completion
on the critical line. -/
theorem dedekindXiZeros_on_criticalLine
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC K s = 0 → s.re = 1/2)
    (ρ : dedekindXiZeros K) : (ρ : ℂ).re = 1/2 := by
  let s : ℂ := ρ
  have hs : dedekindXi K s = 0 := by
    by_contra h
    have ha := (differentiable_toMeromorphicNFOn_mul_completedDedekindZeta K).analyticAt s
    exact (ha.notMem_divisor_support_of_ne_zero h) ρ.property
  have h₁ : s.re < 1 := re_lt_one_of_toMeromorphicNFOn_mul_completedDedekindZeta_eq_zero K hs
  have h₀ : 0 < s.re := by
    have h := re_lt_one_of_toMeromorphicNFOn_mul_completedDedekindZeta_eq_zero K
      (show dedekindXi K (1-s) = 0 by rw [dedekindXi_one_sub K, hs])
    rw [Complex.sub_re, Complex.one_re] at h
    linarith
  have hs₀ : s ≠ 0 := Complex.ne_zero_of_re_pos h₀
  have hs₁ : s ≠ 1 := ne_of_apply_ne re (ne_of_lt (by simpa only [one_re] using h₁))
  have hcomp : completedDedekindZeta K s = 0 := by
    have h := toMeromorphicNFOn_mul_completedDedekindZeta_eq K hs₀ hs₁
    rw [dedekindXi, h] at hs
    exact (mul_eq_zero.mp hs).resolve_left (mul_ne_zero hs₀ (sub_ne_zero.mpr hs₁))
  apply hGRH s h₀ h₁
  rw [dedekindZetaC_eq_mul_completedDedekindZeta K hs₀ hs₁, hcomp, mul_zero]

private abbrev gammaFactors := (dedekindZetaData K).gammaFactor

/-- Logarithmic differentiation of the product expressing the cleared
completion in terms of the continued Dedekind zeta function. -/
private theorem logDeriv_dedekindXi {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1)
    (hγ : gammaFactors K s ≠ 0) (hζ : dedekindZetaC K s ≠ 0) :
    logDeriv (dedekindXi K) s = s⁻¹ + (s - 1)⁻¹ + log ((|discr K| : ℤ) : ℂ) / 2 +
      logDeriv (gammaFactors K) s + logDeriv (dedekindZetaC K) s := by
  let D : ℂ := ((|discr K| : ℤ) : ℂ)
  have hD : D ≠ 0 := Int.cast_ne_zero.mpr (abs_ne_zero.mpr (discr_ne_zero K))
  have hA (z : ℂ) : D ^ (z / 2) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hD)
  have hdA (z : ℂ) : DifferentiableAt ℂ (fun w : ℂ ↦ D ^ (w / 2)) z :=
    (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ w / 2) z).const_cpow (.inl hD)
  have haγ := (dedekindZetaData K).analyticAt_gammaFactor hγ
  have heq : dedekindXi K =ᶠ[𝓝 s] fun z ↦
      z * (z - 1) * (D ^ (z / 2) * gammaFactors K z * dedekindZetaC K z) := by
    filter_upwards [eventually_ne_nhds h₀, eventually_ne_nhds h₁,
      haγ.continuousAt.eventually_ne hγ] with z hz₀ hz₁ hzγ
    rw [dedekindXi, toMeromorphicNFOn_mul_completedDedekindZeta_eq K hz₀ hz₁,
      dedekindZetaC_eq_mul_completedDedekindZeta K hz₀ hz₁]
    have hneg : D ^ (-z / 2) = (D ^ (z / 2))⁻¹ := by rw [neg_div, cpow_neg]
    rw [hneg, gammaFactors, dedekindZetaData_gammaFactor]
    rw [dedekindZetaData_gammaFactor] at hzγ
    have hR := left_ne_zero_of_mul hzγ
    have hC := right_ne_zero_of_mul hzγ
    rw [inv_pow, inv_pow]
    field_simp [hA z, hR, hC]
  have hz₁ : s - 1 ≠ 0 := sub_ne_zero.mpr h₁
  have hdζ := (analyticAt_dedekindZetaC K h₁).differentiableAt
  have hdγ := haγ.differentiableAt
  have hsub : logDeriv (fun z : ℂ ↦ z - 1) s = (s - 1)⁻¹ := by
    simp [logDeriv_apply]
  have hpow : logDeriv (fun z : ℂ ↦ D ^ (z / 2)) s = log D / 2 := by
    have h := logDeriv_comp (f := fun z : ℂ ↦ D ^ z) (g := fun z : ℂ ↦ z / 2)
      (differentiableAt_id.const_cpow (.inl hD)) (by fun_prop) (x := s)
    simpa [Function.comp_def, logDeriv_const_cpow hD, div_eq_mul_inv] using h
  rw [(logDeriv_congr_nhds heq).eq_of_nhds,
    logDeriv_fun_mul (f := fun z ↦ z * (z - 1))
      (g := fun z ↦ D ^ (z / 2) * gammaFactors K z * dedekindZetaC K z) s
      (mul_ne_zero h₀ hz₁) (mul_ne_zero (mul_ne_zero (hA s) hγ) hζ)
      (by fun_prop) (((hdA s).mul hdγ).mul hdζ),
    logDeriv_fun_mul (f := fun z ↦ z) (g := fun z ↦ z - 1) s h₀ hz₁ (by fun_prop) (by fun_prop),
    logDeriv_fun_mul (f := fun z ↦ D ^ (z / 2) * gammaFactors K z) (g := dedekindZetaC K) s
      (mul_ne_zero (hA s) hγ) hζ ((hdA s).mul hdγ) hdζ,
    logDeriv_fun_mul (f := fun z ↦ D ^ (z / 2)) (g := gammaFactors K) s (hA s) hγ (hdA s) hdγ,
    logDeriv_id', one_div, hsub, hpow]
  ring

private theorem logDeriv_dedekindZetaC_two_re_nonpos :
    (logDeriv (dedekindZetaC K) (2 : ℂ)).re ≤ 0 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  let a (j : ℕ) : ℂ := (primeVonMangoldtCoeff K Set.univ j : ℂ)
  have hsum : HasSum (LSeries.term a 2) (-logDeriv (dedekindZeta K) 2) := by
    simpa only [LSeriesHasSum, a, logDeriv_apply, neg_div] using
      LSeriesHasSum_primeVonMangoldtCoeff_univ (K := K) hs
  have hre := Complex.reCLM.hasSum hsum
  have hterm (j : ℕ) : 0 ≤ (LSeries.term a 2 j).re := by
    by_cases hj : j = 0
    · simp [hj]
    rw [LSeries.term_of_ne_zero hj, show (2 : ℂ) = (2 : ℕ) by norm_num,
      Complex.cpow_natCast]
    unfold a
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    exact div_nonneg (primeVonMangoldtCoeff_nonneg (K := K) _ _) (sq_nonneg _)
  have hnon : 0 ≤ ∑' j, Complex.reCLM (LSeries.term a 2 j) := by
    exact tsum_nonneg (fun j => by simpa only [Complex.reCLM_apply] using hterm j)
  rw [hre.tsum_eq, Complex.reCLM_apply, Complex.neg_re] at hnon
  rw [(logDeriv_congr_nhds (dedekindZetaC_eventuallyEq_dedekindZeta K hs)).eq_of_nhds]
  linarith

/-- The archimedean derivative contributes two fixed real constants. -/
private theorem logDeriv_gammaFactors_two :
    logDeriv (gammaFactors K) (2 : ℂ) =
      (nrRealPlaces K : ℂ) * logDeriv Gammaℝ 2 +
        (nrComplexPlaces K : ℂ) * logDeriv Gammaℂ 2 := by
  have hR := Gammaℝ_ne_zero_of_re_pos (s := 2) (by norm_num)
  have hC := Gammaℂ_ne_zero_of_re_pos (s := 2) (by norm_num)
  have hEq : gammaFactors K =
      (fun z => Gammaℝ z ^ nrRealPlaces K * Gammaℂ z ^ nrComplexPlaces K) :=
    funext (dedekindZetaData_gammaFactor K)
  rw [hEq, logDeriv_fun_mul (f := fun z => Gammaℝ z^nrRealPlaces K)
    (g := fun z => Gammaℂ z^nrComplexPlaces K) 2
    (pow_ne_zero _ hR) (pow_ne_zero _ hC)
    ((differentiableAt_Gammaℝ hR).pow _) ((differentiableAt_Gammaℂ hC).pow _),
    logDeriv_fun_pow (differentiableAt_Gammaℝ hR), logDeriv_fun_pow (differentiableAt_Gammaℂ hC)]

private theorem realPlusComplexPlaces_le_degree :
    (nrRealPlaces K : ℝ) + nrComplexPlaces K ≤ Module.finrank ℚ K := by
  exact_mod_cast (show nrRealPlaces K + nrComplexPlaces K ≤ Module.finrank ℚ K by
    have h := card_add_two_mul_card_eq_rank K
    omega)

/-- A fixed constant for the two gamma logarithmic derivatives at 2. -/
def dedekindDerivativeConstant : ℝ :=
  3 + ‖logDeriv Gammaℝ (2 : ℂ)‖ + ‖logDeriv Gammaℂ (2 : ℂ)‖

/-- A uniform bound at the single real point 2. -/
theorem logDeriv_dedekindXi_two_re_le :
    (logDeriv (dedekindXi K) (2 : ℂ)).re ≤
      dedekindDerivativeConstant * (Real.log |(discr K : ℝ)| + Module.finrank ℚ K) := by
  have hR := Gammaℝ_ne_zero_of_re_pos (s := 2) (by norm_num)
  have hC := Gammaℂ_ne_zero_of_re_pos (s := 2) (by norm_num)
  have hgamma : gammaFactors K 2 ≠ 0 := by
    rw [gammaFactors, dedekindZetaData_gammaFactor]
    exact mul_ne_zero (pow_ne_zero _ hR) (pow_ne_zero _ hC)
  have hz : dedekindZetaC K 2 ≠ 0 :=
    dedekindZetaC_ne_zero_of_one_le_re K (by norm_num) (by norm_num)
  have hEq := congrArg Complex.re
    (logDeriv_dedekindXi K (s := 2) (by norm_num) (by norm_num) hgamma hz)
  rw [logDeriv_gammaFactors_two K] at hEq
  simp only [Complex.add_re, Complex.natCast_im, Complex.natCast_re, Complex.mul_re,
    zero_mul, sub_zero, Complex.div_ofNat_re, ← Complex.ofReal_intCast,
    Complex.log_ofReal_re, Int.cast_abs] at hEq
  norm_num [Complex.inv_re, Complex.normSq_apply] at hEq
  let n : ℝ := Module.finrank ℚ K
  let L := Real.log |(discr K : ℝ)|
  let R := ‖logDeriv Gammaℝ (2 : ℂ)‖
  let C := ‖logDeriv Gammaℂ (2 : ℂ)‖
  have hn : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have hwR : (nrRealPlaces K : ℝ) ≤ n := by
    linarith [realPlusComplexPlaces_le_degree K, Nat.cast_nonneg (α := ℝ) (nrComplexPlaces K)]
  have hwC : (nrComplexPlaces K : ℝ) ≤ n := by
    linarith [realPlusComplexPlaces_le_degree K, Nat.cast_nonneg (α := ℝ) (nrRealPlaces K)]
  have hRbound : (nrRealPlaces K : ℝ) * (logDeriv Gammaℝ (2 : ℂ)).re ≤ n*R := by
    calc
      _ ≤ (nrRealPlaces K : ℝ)*R := mul_le_mul_of_nonneg_left
        (Complex.re_le_norm _) (Nat.cast_nonneg _)
      _ ≤ n*R := mul_le_mul_of_nonneg_right hwR (norm_nonneg _)
  have hCbound : (nrComplexPlaces K : ℝ) * (logDeriv Gammaℂ (2 : ℂ)).re ≤ n*C := by
    calc
      _ ≤ (nrComplexPlaces K : ℝ)*C := mul_le_mul_of_nonneg_left
        (Complex.re_le_norm _) (Nat.cast_nonneg _)
      _ ≤ n*C := mul_le_mul_of_nonneg_right hwC (norm_nonneg _)
  have hζ := logDeriv_dedekindZetaC_two_re_nonpos K
  have hLin : (logDeriv (dedekindXi K) (2 : ℂ)).re ≤ 3/2 + L/2 + n*R + n*C := by
    dsimp [n, L, R, C] at *
    simp only [Real.log_abs] at *
    linarith
  change _ ≤ (3+R+C)*(L+n)
  have hRx : 0 ≤ R*L := mul_nonneg (norm_nonneg _) hL
  have hCx : 0 ≤ C*L := mul_nonneg (norm_nonneg _) hL
  nlinarith only [hLin, hRx, hCx, hn, hL]

/-- The global zero weight is bounded with a single constant for all fields. -/
theorem tsum_dedekindXi_derivativeWeight_le :
    (∑' ρ : dedekindXiZeros K, ((MeromorphicOn.divisor (dedekindXi K) univ ρ).toNat : ℝ) *
      dedekindDerivativeWeight ρ) ≤
        2 * dedekindDerivativeConstant * (Real.log |(discr K : ℝ)| + Module.finrank ℚ K) := by
  rw [(hasSum_dedekindXi_derivativeWeight K).tsum_eq]
  nlinarith only [logDeriv_dedekindXi_two_re_le K]

/-- The gamma corrections are bounded by a universal constant times the
field degree, since the spacings 1 and 2 are fixed. -/
theorem exists_uniform_dedekindGammaCorrection_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Type*) [Field K] [NumberField K],
      ∀ y ≥ (1 : ℝ), ‖dedekindZetaRieszGammaCorrection K y‖ ≤ A*(Module.finrank ℚ K : ℝ) := by
  obtain ⟨A, hA⟩ := exists_norm_rieszGammaCorrection_le zero_lt_two zero_lt_two
  obtain ⟨B, hB⟩ := exists_norm_rieszGammaCorrection_le zero_lt_one zero_lt_one
  refine ⟨|A| + |B|, add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  intro K _ _ y hy
  have hR : ‖rieszGammaCorrection 2 2 y‖ ≤ |A| := calc
    _ ≤ A*y^(-2 : ℝ) := hA y hy
    _ ≤ |A| * 1 := mul_le_mul (le_abs_self _) (Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num))
      (by positivity) (abs_nonneg _)
    _ = _ := mul_one _
  have hC : ‖rieszGammaCorrection 1 1 y‖ ≤ |B| := calc
    _ ≤ B*y^(-1 : ℝ) := hB y hy
    _ ≤ |B| * 1 := mul_le_mul (le_abs_self _) (Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num))
      (by positivity) (abs_nonneg _)
    _ = _ := mul_one _
  have hdegree := realPlusComplexPlaces_le_degree K
  rw [dedekindZetaRieszGammaCorrection_def]
  calc
    _ ≤ ‖(nrRealPlaces K : ℂ) * rieszGammaCorrection 2 2 y‖ +
        ‖(nrComplexPlaces K : ℂ) * rieszGammaCorrection 1 1 y‖ := norm_add_le _ _
    _ ≤ (nrRealPlaces K : ℝ)*|A| + (nrComplexPlaces K : ℝ)*|B| := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact add_le_add (mul_le_mul_of_nonneg_left hR (by positivity))
        (mul_le_mul_of_nonneg_left hC (by positivity))
    _ ≤ (Module.finrank ℚ K : ℝ)*|A| + (Module.finrank ℚ K : ℝ)*|B| := by
      have hR' : (nrRealPlaces K : ℝ) ≤ Module.finrank ℚ K :=
        le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hdegree
      have hC' : (nrComplexPlaces K : ℝ) ≤ Module.finrank ℚ K :=
        le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hdegree
      exact add_le_add (mul_le_mul_of_nonneg_right hR' (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hC' (abs_nonneg _))
    _ = _ := by ring

/-- The absolute norm of the logarithmic correction's coefficient is at
most the number field degree. -/
theorem dedekindRiesz_originCoeff_norm_le :
    ‖(nrRealPlaces K : ℂ) + nrComplexPlaces K - 1‖ ≤ (Module.finrank ℚ K : ℝ) := by
  have hPos : 1 ≤ (nrRealPlaces K : ℝ) + nrComplexPlaces K := by
    exact_mod_cast (show 1 ≤ nrRealPlaces K + nrComplexPlaces K by
      have h := card_add_two_mul_card_eq_rank K
      have hp : 0 < Module.finrank ℚ K := Module.finrank_pos
      omega)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
  linarith [realPlusComplexPlaces_le_degree K]

end Hilbert326TauCeti
