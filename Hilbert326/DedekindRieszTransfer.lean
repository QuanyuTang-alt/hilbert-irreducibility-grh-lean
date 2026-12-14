module

public import Hilbert326.AnalyticPrimeTransfer
public import Hilbert326.RieszZeroKernel
public import Hilbert326.DedekindLogDerivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual Tau Ceti first-Riesz formula gives the uniform reciprocal-norm
tent estimate after the global Hadamard bound. The additive offset need
not be bounded because it cancels in the tent difference. -/

@[expose] public noncomputable section

open Complex NumberField NumberField.InfinitePlace Set

namespace Hilbert326TauCeti

open TauCeti TauCeti.LFunctions Hilbert326

variable (K : Type) [Field K] [NumberField K]

/-- The actual Tau Ceti coefficients, regrouped by norm. -/
def dedekindCoeff (n : ℕ) : ℝ := primeVonMangoldtCoeff K univ n

theorem dedekindCoeff_zero : dedekindCoeff K 0 = 0 := by
  simp [dedekindCoeff]

theorem riesz_vonMangoldt_eq_reciprocal {y : ℝ} (hy : 0 ≤ y) :
    rieszSum (normCoeff K IdealArithmeticFunction.vonMangoldt) y =
      (reciprocalRieszSum (dedekindCoeff K) y : ℂ) := by
  rw [reciprocalRieszSum_eq_inclusive (dedekindCoeff K) (dedekindCoeff_zero K) hy,
    rieszSum_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    Finset.Ico_add_one_right_eq_Icc]
  simp only [dedekindCoeff_zero K, zero_mul, zero_add, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_one]
  refine Finset.sum_congr rfl ?_
  intro j _
  exact congrArg (fun z : ℂ => z*((y : ℂ)/(j : ℂ)-1)) (normCoeff_vonMangoldt (K := K) j)

/-- The real linear coefficient in the exact formula. -/
def dedekindRieszLinear : ℝ := -(1+NumberField.eulerKroneckerConstant K)

theorem dedekindRieszRemainder_cast {y : ℝ} (hy : 0 ≤ y) :
    (reciprocalRieszRemainder (dedekindCoeff K) (dedekindRieszLinear K) y : ℂ) =
      (1 : PrimitiveRayClassCharacter K).rieszRemainder y := by
  rw [PrimitiveRayClassCharacter.rieszRemainder_one, riesz_vonMangoldt_eq_reciprocal K hy]
  unfold reciprocalRieszRemainder dedekindRieszLinear
  push_cast
  ring

/-- The absolute zero-side bound with the entire dependence on the field
coming from the degree and the discriminant. -/
theorem norm_dedekindRieszZeroSeries_le
    (hGRH : ∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC K s = 0 → s.re = 1/2)
    {y : ℝ} (hy : 0 < y) :
    ‖rieszZeroSeries (dedekindXi K) y‖ ≤
      6*dedekindDerivativeConstant*(Real.log |(discr K : ℝ)| + Module.finrank ℚ K)*Real.sqrt y := by
  let m (ρ : dedekindXiZeros K) := (MeromorphicOn.divisor (dedekindXi K) univ ρ).toNat
  have hs : Summable (fun ρ : dedekindXiZeros K =>
      (m ρ : ℝ)*rieszLogDerivativeWeight (ρ : ℂ)) :=
    (hasSum_dedekindXi_derivativeWeight K).summable
  have hC : (∑' ρ : dedekindXiZeros K, (m ρ : ℝ)*rieszLogDerivativeWeight (ρ : ℂ)) ≤
      2*dedekindDerivativeConstant*(Real.log |(discr K : ℝ)| + Module.finrank ℚ K) :=
    tsum_dedekindXi_derivativeWeight_le K
  have he : rieszZeroSeries (dedekindXi K) y =
      ∑' ρ : dedekindXiZeros K, (m ρ : ℂ)*rieszZeroKernel (ρ : ℂ) y := by
    rw [rieszZeroSeries_def]
    apply tsum_congr
    intro ρ
    unfold rieszZeroKernel
    dsimp [m]
    ring
  rw [he]
  refine (norm_rieszZeroSeries_le_of_logDerivativeWeight Subtype.val m
    (dedekindXiZeros_on_criticalLine K hGRH) hs hC hy).trans_eq ?_
  ring

/-- The zero-side constant term cancels in the band and need not be uniform. -/
def dedekindRieszOffset : ℝ := (logDerivFinitePart (dedekindZetaC K) 0).re

theorem exists_uniform_shifted_dedekindRiesz_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : Type) [Field K] [NumberField K],
      (∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC K s = 0 → s.re = 1/2) →
      ∀ y ≥ (1 : ℝ),
        |reciprocalRieszRemainder (dedekindCoeff K) (dedekindRieszLinear K) y -
            dedekindRieszOffset K| ≤
          A * (Real.log |(discr K : ℝ)| + Module.finrank ℚ K) * Real.sqrt y := by
  obtain ⟨G, hG, hGamma⟩ := exists_uniform_dedekindGammaCorrection_bound
  refine ⟨6*dedekindDerivativeConstant+G+3, by
    unfold dedekindDerivativeConstant; positivity, ?_⟩
  intro K _ _ hGRH y hy
  let d := Real.log |(discr K : ℝ)|
  let n : ℝ := Module.finrank ℚ K
  have hy₀ : 0 < y := by linarith
  have hys : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy
  have hd : 0 ≤ d := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlog' : Real.log y ≤ 2*Real.sqrt y := by
    have h := Real.log_le_rpow_div hy₀.le (show (0 : ℝ) < 1/2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    nlinarith only [h]
  let Z := rieszZeroSeries (dedekindXi K) y
  let Gamma := dedekindZetaRieszGammaCorrection K y
  let O := ((nrRealPlaces K : ℂ) + nrComplexPlaces K - 1) * (1+(Real.log y : ℂ))
  have hEq : reciprocalRieszRemainder (dedekindCoeff K) (dedekindRieszLinear K) y -
      dedekindRieszOffset K = (Z+Gamma+O).re := by
    have h := congrArg Complex.re
      ((dedekindRieszRemainder_cast K hy₀.le).trans
        ((PrimitiveRayClassCharacter.rieszRemainder_one_eq_dedekindZetaRieszZeroSide K hy).trans
          (dedekindZetaRieszZeroSide_def K y)))
    simp only [Complex.ofReal_re, Complex.add_re] at h
    dsimp [Z, Gamma, O, dedekindRieszOffset]
    linarith only [h]
  have hZ : ‖Z‖ ≤ 6*dedekindDerivativeConstant*(d+n)*Real.sqrt y :=
    norm_dedekindRieszZeroSeries_le K hGRH hy₀
  have hGa : ‖Gamma‖ ≤ G*(d+n)*Real.sqrt y :=
    (hGamma K y hy).trans (calc
      _ ≤ G*(d+n) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) hG
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hys)
  have hO : ‖O‖ ≤ 3*(d+n)*Real.sqrt y := by
    dsimp [O]
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity : 0 ≤ 1 + Real.log y)]
    calc
      _ ≤ n*(3*Real.sqrt y) := mul_le_mul (dedekindRiesz_originCoeff_norm_le K)
        (by linarith) (by positivity) hn
      _ ≤ _ := by nlinarith only [mul_nonneg hd (Real.sqrt_nonneg y)]
  rw [hEq]
  calc
    _ ≤ ‖Z+Gamma+O‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Z‖+‖Gamma‖+‖O‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      change _ ≤ (6*dedekindDerivativeConstant+G+3)*(d+n)*Real.sqrt y
      nlinarith only [hZ, hGa, hO]

/-- The full, uniform tent estimate for Tau Ceti's actual norm coefficients.
It uses only GRH for the single field appearing in the coefficient sum. -/
theorem exists_uniform_tauCetiTent_bound :
    ∃ A : ℝ, 0 < A ∧ ∀ (K : Type) [Field K] [NumberField K],
      (∀ s : ℂ, 0 < s.re → s.re < 1 → dedekindZetaC K s = 0 → s.re = 1/2) →
      ∀ x ≥ (3 : ℝ),
        |dyadicTentCoefficientSum (dedekindCoeff K) x - x*dyadicTentMainConstant| ≤
          A*(Real.log |(discr K : ℝ)| + Module.finrank ℚ K)*Real.sqrt x := by
  obtain ⟨A, hA, hR⟩ := exists_uniform_shifted_dedekindRiesz_bound
  refine ⟨8*A, by positivity, fun K _ _ hGRH x hx => ?_⟩
  let d := Real.log |(discr K : ℝ)|
  let n : ℝ := Module.finrank ℚ K
  have hd : 0 ≤ d := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have h := dyadicTentCoefficientSum_bound_of_shiftedRiesz (dedekindCoeff K)
    (dedekindRieszLinear K) (dedekindRieszOffset K) (show 0 < x by linarith)
    (show 0 ≤ A*(d+n) by positivity)
    (fun y hy => hR K hGRH y (by linarith [hy.1]))
  simpa [d, n, mul_assoc] using h

end Hilbert326TauCeti
