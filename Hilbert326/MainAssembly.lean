module

public import Hilbert326.GoodPrimePointBound
public import Hilbert326.TentAssembly

/-! Assemble the coefficient-field estimate and the affine point bound into
the exceptional-specialization estimate. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326

/-- A field-uniform analytic bound and the affine point bound imply the
exceptional-set estimate. Each field to which GRH is applied has degree at most d. -/
theorem exceptional_of_psi_tent_and_affine_weil
    {A : ℝ} (hA : 0 ≤ A) (weil : AffinePlaneWeilUpper)
    (psi : ∀ (K : Type) [Field K] [NumberField K],
      (∀ (Z : ℂ → ℂ), IsDedekindZeta K Z → ∀ s : ℂ,
        0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2) →
      ∀ x : ℝ, 3 ≤ x →
        |dyadicTentCoefficientSum (numberFieldPsiCoefficient K) x -
          x*dyadicTentMainConstant| ≤
          A*(Real.log |(NumberField.discr K : ℝ)| + Module.finrank ℚ K)*Real.sqrt x) :
    ExceptionalStatement := by
  let B := A + 4
  let C : ℝ := 64
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by norm_num [C]
  let D := 21*B + 20 + (B*(C+1)+4*C)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hField (K : Type) [Field K] [NumberField K]
      (hGRH : ∀ (Z : ℂ → ℂ), IsDedekindZeta K Z → ∀ s : ℂ,
        0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2)
      (x : ℝ) (hx : 3 ≤ x) :
      |degreeOneTentPrimeSum K x - x*dyadicTentMainConstant| ≤
        B*(Real.log |(NumberField.discr K : ℝ)| +
          (Module.finrank ℚ K : ℝ)*Real.log (2*x))*(Real.sqrt x*Real.log (2*x)) :=
    degreeOneTentPrimeSum_bound_of_uniform_psiTent K hx hA (psi K hGRH x hx)
  apply exceptional_of_tent_prime_band_estimates hD
  · intro P hY hi hGRH x hx t ht
    have lower := fiber_tent_lower_of_degree_one_estimate hB
      (fun K _ _ hK u hu => by
        have h := (abs_le.mp (hField K hK u hu)).1
        linarith only [h]) P hY hi hGRH x hx t ht
    refine le_trans ?_ lower
    have hM := (original_degree_complexity P hY).2.2
    have hL := Real.log_nonneg (show 1 ≤ 2*x by linarith)
    have hLt := Real.log_nonneg (show 1 ≤ 2+|(t : ℝ)| by linarith [abs_nonneg (t : ℝ)])
    have hcoef : 21*B+20 ≤ D := le_add_of_nonneg_right (by positivity)
    gcongr <;> positivity
  · intro P hY hi hGRH x hx
    obtain ⟨g, hg, hdeg, _, _⟩ := primitiveCurve_actual_component P hY hi MonomialOrder.lex
    let K := componentCoefficientField (k := ℚ) g
    obtain ⟨S, hS, hbad, hgood⟩ := primitiveCurve_good_prime_point_bound weil P hY hi g hg
    have hM := (original_degree_complexity P hY).2.2
    have hL := Real.log_nonneg (show 1 ≤ 2*x by linarith)
    have hdisc : Real.log |(NumberField.discr K : ℝ)| ≤
        C*(P.totalDegree : ℝ)^2*complexity P :=
      (primitive_component_discr_budget P hY hi g hg).trans (by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_right (by norm_num [C]) (sq_nonneg _))
    have hGood (p : ℕ) (hp : p.Prime) (hn : p ∉ S) :
        ((@planePoints (primitiveFiber P) p ⟨hp.ne_zero⟩).card : ℝ) ≤
          (degreeOneCount K p : ℝ)*p + C*(P.totalDegree : ℝ)^2*Real.sqrt p := by
      refine (hgood p hp hn).trans ?_
      refine add_le_add le_rfl ?_
      calc
        2 * Real.sqrt p * (P.totalDegree : ℝ)^2 =
            2 * (P.totalDegree : ℝ)^2 * Real.sqrt p := by ring
        _ ≤ C*(P.totalDegree : ℝ)^2*Real.sqrt p := by
          gcongr <;> norm_num [C]
    have hPrime := (abs_le.mp (hField K (hGRH K hdeg) x hx)).2
    have upper := plane_tent_upper_of_good_reduction_estimate P hY hi K S hS hx hB hC hdeg
      hdisc hbad hGood (by linarith only [hPrime])
    refine upper.trans ?_
    have hcoef : B*(C+1)+4*C ≤ D := le_add_of_nonneg_left (by positivity)
    gcongr <;> positivity

end Hilbert326.Revised
