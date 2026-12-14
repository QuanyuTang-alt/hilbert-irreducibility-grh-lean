module

public import Hilbert326.AnalyticPrimeTransfer
public import Hilbert326.FiberBand
public import Hilbert326.PrimePowerTail

/-! The reciprocal-norm tent applied to the actual number-field Chebyshev
coefficients. The removal of higher prime powers uses the same uniform
square-root estimate as for the sharp dyadic band. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Finset

private theorem primePowerWeight_nonneg (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) (N : ℕ) :
    0 ≤ ∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q N := by
  apply sum_nonneg
  intro Q hQ
  unfold primeIdealPowerWeight
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
    (by exact_mod_cast hp.one_le.trans (prime_le_norm hp hQ)))

private theorem primePowerWeight_mono (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) {N M : ℕ} (hNM : N ≤ M) :
    (∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q N) ≤
      ∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q M := by
  apply sum_le_sum
  intro Q hQ
  unfold primeIdealPowerWeight
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.log_mono_right hNM)
    (Real.log_nonneg (by exact_mod_cast hp.one_le.trans (prime_le_norm hp hQ)))

theorem numberFieldPsi_monotone (K : Type) [Field K] [NumberField K] :
    Monotone (numberFieldPsi K) := by
  intro N M hNM
  unfold numberFieldPsi
  calc
    _ ≤ ∑ p ∈ N.primesLE, ∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q M :=
      sum_le_sum (fun p hp => primePowerWeight_mono K (Nat.prime_of_mem_primesLE hp) hNM)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hNM)
      (fun p hp _ => primePowerWeight_nonneg K (Nat.prime_of_mem_primesLE hp) M)

/-- The inclusive psi coefficient, in the real normalization. -/
def numberFieldPsiCoefficient (K : Type) [Field K] [NumberField K] (j : ℕ) : ℝ :=
  if j = 0 then 0 else numberFieldPsi K j - numberFieldPsi K (j-1)

theorem numberFieldPsiCoefficient_nonneg (K : Type) [Field K] [NumberField K] (j : ℕ) :
    0 ≤ numberFieldPsiCoefficient K j := by
  unfold numberFieldPsiCoefficient
  split
  · exact le_rfl
  · exact sub_nonneg.mpr (numberFieldPsi_monotone K (Nat.sub_le _ _))

theorem sharpCoefficientSum_numberFieldPsiCoefficient
    (K : Type) [Field K] [NumberField K] (x : ℝ) :
    sharpCoefficientSum (numberFieldPsiCoefficient K) x = numberFieldPsi K ⌊x⌋₊ := by
  unfold sharpCoefficientSum
  generalize ⌊x⌋₊ = N
  induction N with
  | zero => simp [numberFieldPsiCoefficient, numberFieldPsi, Nat.primesLE_eq_filter_range,
      Finset.filter_singleton, Nat.not_prime_zero]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [numberFieldPsiCoefficient, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      ring

/-- The coefficient of the norm-p, residue-degree-one part. -/
def numberFieldThetaCoefficient (K : Type) [Field K] [NumberField K] (j : ℕ) : ℝ :=
  if j.Prime then (degreeOneCount K j : ℝ) * Real.log (j : ℝ) else 0

theorem sharpCoefficientSum_numberFieldThetaCoefficient
    (K : Type) [Field K] [NumberField K] (x : ℝ) :
    sharpCoefficientSum (numberFieldThetaCoefficient K) x = numberFieldTheta K ⌊x⌋₊ := by
  unfold sharpCoefficientSum numberFieldThetaCoefficient numberFieldTheta
  rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]

/-- The higher-power contribution is nonnegative at each individual norm. -/
theorem numberFieldThetaCoefficient_le_psiCoefficient (K : Type) [Field K] [NumberField K]
    (j : ℕ) : numberFieldThetaCoefficient K j ≤ numberFieldPsiCoefficient K j := by
  classical
  by_cases hj : j.Prime
  · have hjpos := hj.pos
    have ha : (j-1).primesLE = j.primesLE.erase j := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_erase]
      constructor
      · rintro ⟨hle, hp⟩
        exact ⟨by omega, by omega, hp⟩
      · rintro ⟨hne, hle, hp⟩
        exact ⟨by omega, hp⟩
    let s := (j-1).primesLE
    let w (N p : ℕ) := ∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q N
    have hs : j ∈ j.primesLE := Nat.mem_primesLE.mpr ⟨le_rfl, hj⟩
    have hsplit : numberFieldPsi K j = (∑ p ∈ s, w j p) + w j j := by
      unfold numberFieldPsi
      change (∑ p ∈ j.primesLE, w j p) = (∑ p ∈ s, w j p) + w j j
      rw [show s = j.primesLE.erase j from ha, sum_erase_add _ _ hs]
    have hmono : numberFieldPsi K (j-1) ≤ ∑ p ∈ s, w j p :=
      sum_le_sum (fun p hp => primePowerWeight_mono K (Nat.prime_of_mem_primesLE hp)
        (Nat.sub_le j 1))
    have hone := degreeOneWeight_le_powerWeight K hj (show j ≤ j from le_rfl)
    unfold numberFieldThetaCoefficient numberFieldPsiCoefficient
    rw [ite_eq_left hj, ite_eq_right hj.ne_zero, hsplit]
    change (degreeOneCount K j : ℝ)*Real.log (j : ℝ) ≤ _ - numberFieldPsi K (j-1)
    linarith only [hone, hmono]
  · simpa only [numberFieldThetaCoefficient, ite_eq_right hj] using numberFieldPsiCoefficient_nonneg K j

/-- The tent-weighted degree-one prime sum, expressed on the same dyadic
band as the algebraic and geometric root-count sums. -/
def degreeOneTentPrimeSum (K : Type) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  ∑ p ∈ dyadicPrimes x, (degreeOneCount K p : ℝ) * (Real.log (p : ℝ) * dyadicTentWeight x p)

theorem dyadicTentCoefficientSum_numberFieldThetaCoefficient
    (K : Type) [Field K] [NumberField K] (x : ℝ) :
    dyadicTentCoefficientSum (numberFieldThetaCoefficient K) x = degreeOneTentPrimeSum K x := by
  classical
  unfold dyadicTentCoefficientSum degreeOneTentPrimeSum
  rw [dyadicPrimes, Nat.primesLE_eq_filter_range, Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases hx : x < (p : ℝ)
    · simp [numberFieldThetaCoefficient, hp, hx, mul_assoc]
    · simp [numberFieldThetaCoefficient, hp, hx, dyadicTentWeight_eq_zero_below (le_of_not_gt hx)]
  · simp [numberFieldThetaCoefficient, hp]

/-- The tent can only decrease the higher-power excess, so its error remains
bounded by the actual sharp higher-power excess at the larger endpoint. -/
theorem psiTent_sub_degreeOneTent (K : Type) [Field K] [NumberField K]
    {x : ℝ} (hx : 0 ≤ x) :
    let E := dyadicTentCoefficientSum (numberFieldPsiCoefficient K) x - degreeOneTentPrimeSum K x
    0 ≤ E ∧ E ≤ numberFieldPsi K ⌊2*x⌋₊ - numberFieldTheta K ⌊2*x⌋₊ := by
  dsimp
  rw [← dyadicTentCoefficientSum_numberFieldThetaCoefficient]
  unfold dyadicTentCoefficientSum
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  constructor
  · exact sum_nonneg (fun j _ => mul_nonneg
      (sub_nonneg.mpr (numberFieldThetaCoefficient_le_psiCoefficient K j))
      (dyadicTentWeight_nonneg x j))
  · calc
      _ ≤ ∑ j ∈ range (⌊2*x⌋₊+1),
          (numberFieldPsiCoefficient K j - numberFieldThetaCoefficient K j) :=
        sum_le_sum (fun j _ => mul_le_of_le_one_right
          (sub_nonneg.mpr (numberFieldThetaCoefficient_le_psiCoefficient K j))
          (dyadicTentWeight_le_one hx j))
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        change sharpCoefficientSum (numberFieldPsiCoefficient K) (2*x) -
          sharpCoefficientSum (numberFieldThetaCoefficient K) (2*x) = _
        rw [sharpCoefficientSum_numberFieldPsiCoefficient, sharpCoefficientSum_numberFieldThetaCoefficient]

/-- A uniform square-root estimate for the tent-weighted psi coefficients
yields the degree-one prime estimate at the same cutoff and main term. -/
theorem degreeOneTentPrimeSum_bound_of_psiTent (K : Type) [Field K] [NumberField K]
    {x E : ℝ} (hx : 3 ≤ x)
    (hψ : |dyadicTentCoefficientSum (numberFieldPsiCoefficient K) x -
      x*dyadicTentMainConstant| ≤ E) :
    |degreeOneTentPrimeSum K x - x*dyadicTentMainConstant| ≤
      E + 4*(Module.finrank ℚ K : ℝ)*Real.sqrt x*Real.log (2*x) := by
  have hx₀ : 0 ≤ x := by linarith
  have hN : 0 < ⌊2*x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hdiff := psiTent_sub_degreeOneTent K hx₀
  dsimp only at hdiff
  have hbound := hdiff.2.trans (numberFieldPsi_sub_theta K hN).2
  have hN' : (⌊2*x⌋₊ : ℝ) ≤ 2*x := Nat.floor_le (by linarith)
  have hN₁ : (1 : ℝ) ≤ ⌊2*x⌋₊ := by exact_mod_cast hN
  have hlog := Real.log_le_log (show 0 < (⌊2*x⌋₊ : ℝ) by linarith) hN'
  have hsqrt : Real.sqrt (⌊2*x⌋₊ : ℝ) ≤ 2 * Real.sqrt x := by
    refine (Real.sqrt_le_sqrt hN').trans ((Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩)
    nlinarith only [Real.sq_sqrt hx₀, hx₀]
  have ht := mul_le_mul
    (mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg (Module.finrank ℚ K))) hlog
    (Real.log_nonneg hN₁) (by positivity)
  have htheta := (abs_le.mp hψ)
  apply abs_le.mpr
  constructor
  · nlinarith only [htheta.1, hbound, ht,
      mul_nonneg (show 0 ≤ (Module.finrank ℚ K : ℝ)*Real.sqrt x by positivity)
        (Real.log_nonneg (by linarith : 1 ≤ 2*x))]
  · nlinarith only [htheta.2, hdiff.1,
      mul_nonneg (show 0 ≤ 4*(Module.finrank ℚ K : ℝ)*Real.sqrt x by positivity)
        (Real.log_nonneg (by linarith : 1 ≤ 2*x))]

/-- The square-root Riesz estimate with log-discriminant and degree supplies
the manuscript's slightly larger prime-band error scale. -/
theorem degreeOneTentPrimeSum_bound_of_uniform_psiTent (K : Type) [Field K] [NumberField K]
    {x A : ℝ} (hx : 3 ≤ x) (hA : 0 ≤ A)
    (hψ : |dyadicTentCoefficientSum (numberFieldPsiCoefficient K) x -
      x*dyadicTentMainConstant| ≤
        A*(Real.log |(NumberField.discr K : ℝ)| + Module.finrank ℚ K)*Real.sqrt x) :
    |degreeOneTentPrimeSum K x - x*dyadicTentMainConstant| ≤
      (A+4)*(Real.log |(NumberField.discr K : ℝ)| +
        (Module.finrank ℚ K : ℝ)*Real.log (2*x))*(Real.sqrt x*Real.log (2*x)) := by
  let d := Real.log |(NumberField.discr K : ℝ)|
  let n : ℝ := Module.finrank ℚ K
  let L := Real.log (2*x)
  have hD : 0 ≤ d := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K))
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hL : 1 ≤ L := by
    have h₄ : Real.log 4 = (2 : ℝ)*Real.log 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show 4 ≤ 2*x by linarith)
    rw [h₄] at h
    dsimp [L]
    linarith [Real.log_two_gt_d9]
  have hB : d+n ≤ d+n*L := by
    nlinarith only [mul_nonneg hn (show 0 ≤ L-1 by linarith)]
  have hq : Real.sqrt x ≤ Real.sqrt x*L := le_mul_of_one_le_right (Real.sqrt_nonneg x) hL
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hB hA) hq
    (Real.sqrt_nonneg x) (show 0 ≤ A*(d+n*L) by positivity)
  have h₂ : 4*n*Real.sqrt x*L ≤ 4*(d+n*L)*(Real.sqrt x*L) := by
    have hdn : n ≤ d+n*L := (le_add_of_nonneg_left hD).trans hB
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdn
      (by norm_num : (0 : ℝ) ≤ 4)) (mul_nonneg (Real.sqrt_nonneg x) (by linarith : 0 ≤ L))
    nlinarith only [h]
  have h := degreeOneTentPrimeSum_bound_of_psiTent K hx hψ
  change _ ≤ (A+4)*(d+n*L)*(Real.sqrt x*L)
  exact h.trans (by nlinarith only [h₁, h₂])

end Hilbert326.Revised
