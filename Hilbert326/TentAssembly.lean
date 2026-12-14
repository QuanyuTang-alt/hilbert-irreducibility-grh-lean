module

public import Hilbert326.RevisedAssembly
public import Hilbert326.TentBandAveraging

/-! Normalize the tent main term before using the same final comparison
as the sharp-band proof. This keeps the exceptional-set scale unchanged. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Finset

/-- The field-uniform tent-band lower estimate implies the arithmetic fiber
estimate with the same tent main coefficient. -/
theorem fiber_tent_lower_of_degree_one_estimate
    {A : ℝ} (hA : 0 ≤ A)
    (primeEstimate : ∀ (K : Type) [Field K] [NumberField K],
      (∀ (Z : ℂ → ℂ), IsDedekindZeta K Z → ∀ s : ℂ,
        0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2) →
      ∀ x : ℝ, 3 ≤ x →
        x*dyadicTentMainConstant - A*(Real.log |(NumberField.discr K : ℝ)| +
          (Module.finrank ℚ K : ℝ)*Real.log (2*x))*(Real.sqrt x*Real.log (2*x)) ≤
          degreeOneTentPrimeSum K x)
    (P : Bivariate) (hY : 0 < yDegree P) (hI : Irreducible (genericFiber P))
    (hGRH : BoundedGRH P.totalDegree) (x : ℝ) (hx : 3 ≤ x) (t : ℤ) (ht : t ∉ discardSet P) :
    ((specializationFactors P t).card : ℝ) * (x*dyadicTentMainConstant) -
      (21*A + 20)*(P.totalDegree : ℝ)^2 *
        (complexity P + Real.log (2*x) + Real.log (2+|(t:ℝ)|)) *
        (Real.sqrt x*Real.log (2*x) + (P.totalDegree : ℝ)) ≤
      fiberTentRootSum (primitiveFiber P) t x := by
  classical
  let β := dyadicTentMainConstant
  have hβ : 0 < β := dyadicTentMainConstant_pos
  let Ksum (K : Type) [Field K] [NumberField K] (u : ℝ) := degreeOneTentPrimeSum K u / β
  let rootSum (Q : Bivariate) (v : ℤ) (u : ℝ) := fiberTentRootSum Q v u / β
  have hprime (K : Type) [Field K] [NumberField K]
      (h : ∀ (Z : ℂ → ℂ), IsDedekindZeta K Z → ∀ s : ℂ,
        0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2)
      (u : ℝ) (hu : 3 ≤ u) :
      u - (A/β)*(Real.log |(NumberField.discr K : ℝ)| +
          (Module.finrank ℚ K : ℝ)*Real.log (2*u))*(Real.sqrt u*Real.log (2*u)) ≤
        Ksum K u := by
    have hh := div_le_div_of_nonneg_right (primeEstimate K h u hu) hβ.le
    convert hh using 1 <;> field_simp [hβ.ne'] <;> ring
  have hroot (Q : Bivariate) (hqY : 0 < yDegree Q) (hqI : Irreducible (genericFiber Q))
      (v : ℤ) (hv : v ∉ discardSet Q) (u : ℝ) (hu : 3 ≤ u) :
      let f := specializeInt (primitiveFiber Q) v
      ∃ hf : f ≠ 0,
        (∑ᶠ I : MaximalSpectrum (fiberAlgebra f), numberFieldFiberSum Ksum f hf I u) -
          (f.natDegree : ℝ) * ((20/β)*(Q.totalDegree : ℝ)^2 *
            (complexity Q + Real.log (2+|(v:ℝ)|))) ≤ rootSum (primitiveFiber Q) v u := by
    let f := specializeInt (primitiveFiber Q) v
    obtain ⟨hf, hb⟩ := fiberTentRootSum_lower Q hqI hqY v hv (show 0 ≤ u by linarith)
    refine ⟨hf, ?_⟩
    let _ := fiberAlgebra_artinian f hf
    let _ := Fintype.ofFinite (MaximalSpectrum (fiberAlgebra f))
    simp only [finsum_eq_sum_of_fintype] at hb ⊢
    change (∑ I : MaximalSpectrum (fiberAlgebra f), fiberFieldTentPrimeSum f hf I u / β) -
      (f.natDegree : ℝ) * ((20/β)*(Q.totalDegree : ℝ)^2 *
        (complexity Q + Real.log (2+|(v:ℝ)|))) ≤ _
    rw [← Finset.sum_div]
    convert (div_le_div_of_nonneg_right hb hβ.le) using 1 <;> ring
  have h := fiber_band_lower_of_normalized_field_estimate Ksum rootSum
    (div_nonneg hA hβ.le) (show 0 ≤ 20/β by positivity) hprime hroot P hY hI hGRH x hx t ht
  have hmul := mul_le_mul_of_nonneg_right h hβ.le
  convert hmul using 1 <;> (try dsimp [rootSum]) <;> field_simp [hβ.ne'] <;> ring

/-- The field's tent estimate, the component forward bound, and the total
logarithmic weight of exceptional primes give the uniform upper plane estimate. -/
theorem plane_tent_upper_of_good_reduction_estimate (P : Bivariate)
    (hY : 0 < yDegree P) (hI : Irreducible (genericFiber P)) (K : Type) [Field K] [NumberField K]
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {x A C : ℝ} (hx : 3 ≤ x) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hdeg : Module.finrank ℚ K ≤ P.totalDegree)
    (hdisc : Real.log |(NumberField.discr K : ℝ)| ≤
        C*(P.totalDegree : ℝ)^2*complexity P)
    (hbad : (∑ p ∈ S, Real.log (p : ℝ)) ≤ C*(P.totalDegree : ℝ)^2*complexity P)
    (hGood : ∀ (p : ℕ) (hp : p.Prime), p ∉ S →
      ((@planePoints (primitiveFiber P) p ⟨hp.ne_zero⟩).card : ℝ) ≤
        (degreeOneCount K p : ℝ)*p + C*(P.totalDegree : ℝ)^2*Real.sqrt p)
    (hprime : degreeOneTentPrimeSum K x ≤ x*dyadicTentMainConstant +
      A*(Real.log |(NumberField.discr K : ℝ)| + (Module.finrank ℚ K : ℝ)*Real.log (2*x)) *
        (Real.sqrt x*Real.log (2*x))) :
    planeTentSum (primitiveFiber P) x ≤ x*dyadicTentMainConstant +
      (A*(C+1)+4*C)*(P.totalDegree : ℝ)^2*(complexity P + Real.log (2*x)) *
        (Real.sqrt x*Real.log (2*x) + (P.totalDegree : ℝ)) := by
  let d : ℝ := P.totalDegree
  let M := complexity P
  let L := Real.log (2*x)
  let B := M+L
  let q := Real.sqrt x*L
  have ⟨hd, _, hM⟩ := original_degree_complexity P hY
  have hd₁ : 1 ≤ d := by dsimp [d]; exact_mod_cast hd
  have hd₀ : 0 ≤ d := by linarith
  have hdₛ : d ≤ d^2 := by nlinarith only [mul_nonneg hd₀ (show 0 ≤ d-1 by linarith)]
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hM₀ : 0 ≤ M := by dsimp [M]; linarith
  have hMB : M ≤ B := le_add_of_nonneg_right hL
  have hLB : L ≤ B := le_add_of_nonneg_left hM₀
  have hB₁ : 1 ≤ B := by dsimp [B, M]; linarith
  have hB : 0 ≤ B := by linarith
  have hq : 0 ≤ q := mul_nonneg (Real.sqrt_nonneg _) hL
  have hdeg' : (Module.finrank ℚ K : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hdeg
  have hprimeBudget : Real.log |(NumberField.discr K : ℝ)| + (Module.finrank ℚ K : ℝ)*L ≤
      (C+1)*d^2*B := calc
    _ ≤ C*d^2*B + d^2*B := add_le_add
      (hdisc.trans (mul_le_mul_of_nonneg_left hMB (by positivity)))
      (mul_le_mul (hdeg'.trans hdₛ) hLB hL (sq_nonneg _))
    _ = _ := by ring
  have hplane := planeTentSum_le_of_good_reduction P
    (fun h => hI.ne_zero (by simp [genericFiber, h])) K S hS hC hx hGood
  have hBad : d*(∑ p ∈ S, Real.log (p : ℝ)) ≤ C*d^2*B*d := calc
    _ ≤ d*(C*d^2*B) := mul_le_mul_of_nonneg_left
      (hbad.trans (mul_le_mul_of_nonneg_left hMB (by positivity))) hd₀
    _ = _ := mul_comm _ _
  have hCount : 3*C*d^2*q ≤ 3*C*d^2*B*q :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hB₁) hq
  have hFin : (A*(C+1))*d^2*B*q + 3*C*d^2*B*q + C*d^2*B*d ≤
      (A*(C+1)+4*C)*d^2*B*(q+d) := by
    have h₁ := mul_nonneg hC (show 0 ≤ d^2*B*q by positivity)
    have h₂ := mul_nonneg (show 0 ≤ A*(C+1)+3*C by positivity) (show 0 ≤ d^2*B*d by positivity)
    nlinarith only [h₁, h₂]
  have hp := hprime.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprimeBudget hA) hq))
  calc
    _ ≤ _ := hplane
    _ ≤ x*dyadicTentMainConstant + ((A*(C+1))*d^2*B*q + 3*C*d^2*B*q + C*d^2*B*d) := by
      change degreeOneTentPrimeSum K x + 3*C*d^2*Real.sqrt x*L +
        d*(∑ p ∈ S, Real.log (p : ℝ)) ≤ _
      nlinarith only [hp, hCount, hBad]
    _ ≤ _ := add_le_add le_rfl hFin

/-- The two tent-band estimates imply the exact exceptional-set conclusion.
The positive tent main coefficient is absorbed into the absolute constant. -/
theorem exceptional_of_tent_prime_band_estimates
    {A : ℝ} (hA : 0 ≤ A)
    (fiberEstimate : ∀ (P : Bivariate), 0 < yDegree P →
      Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
      ∀ (x : ℝ), 3 ≤ x → ∀ (t : ℤ), t ∉ discardSet P →
        ((specializationFactors P t).card : ℝ)*(x*dyadicTentMainConstant) -
          A*(P.totalDegree : ℝ)^2*
            (complexity P + Real.log (2*x) + Real.log (2+|(t:ℝ)|)) *
            (Real.sqrt x*Real.log (2*x) + (P.totalDegree : ℝ)) ≤
          fiberTentRootSum (primitiveFiber P) t x)
    (curveEstimate : ∀ (P : Bivariate), 0 < yDegree P →
      Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
      ∀ (x : ℝ), 3 ≤ x →
        planeTentSum (primitiveFiber P) x ≤ x*dyadicTentMainConstant +
          A*(P.totalDegree : ℝ)^2*(complexity P + Real.log (2*x)) *
            (Real.sqrt x*Real.log (2*x) + (P.totalDegree : ℝ))) :
    ExceptionalStatement := by
  let β := dyadicTentMainConstant
  have hβ : 0 < β := dyadicTentMainConstant_pos
  let r (P : Bivariate) (t : ℤ) (x : ℝ) := fiberTentRootSum P t x / β
  let g (P : Bivariate) (x : ℝ) := planeTentSum P x / β
  refine exceptional_of_weighted_prime_band_estimates r g ?_ ?_ ?_ (div_nonneg hA hβ.le) ?_ ?_
  · intro P t x
    apply div_nonneg _ hβ.le
    unfold fiberTentRootSum
    exact sum_nonneg (fun p _ => mul_nonneg (Nat.cast_nonneg _)
      (tentPrimeLogWeight_nonneg x (dyadicPrimes_prime p.property)))
  · intro P T x hT
    have hs := (summable_sinc_fiberTentRootSum P T x hT).div_const β
    exact hs.congr (fun t => mul_div_assoc _ _ _)
  · intro P T x hT hx hTx
    dsimp [r, g]
    simp_rw [← mul_div_assoc]
    rw [tsum_div_const, fiberTentRootSum_sinc P T hT x hx hTx]
  · intro P hY hI hG x hx t ht
    have H := div_le_div_of_nonneg_right (fiberEstimate P hY hI hG x hx t ht) hβ.le
    convert H using 1 <;> (try dsimp [r]) <;> field_simp [hβ.ne'] <;> ring
  · intro P hY hI hG x hx
    have H := div_le_div_of_nonneg_right (curveEstimate P hY hI hG x hx) hβ.le
    convert H using 1 <;> (try dsimp [g]) <;> field_simp [hβ.ne'] <;> ring

end Hilbert326.Revised
