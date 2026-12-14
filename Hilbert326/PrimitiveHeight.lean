module

public import Hilbert326.PrimitiveFiber
public import Hilbert326.FactorHeight

/-! Linear logarithmic height of the integral primitive part, obtained row by row. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

/-- Every integral coefficient of the primitive part admits a Mignotte bound.
Taking one coefficient in Y commutes with removing the content in X. -/
theorem primitiveFiber_coeff_bound (P : Bivariate) (hP : asY P ≠ 0) (i j : ℕ) :
    ‖(((asY (primitiveFiber P)).coeff i).coeff j : ℂ)‖ ≤
      (2 : ℝ)^P.totalDegree * ((P.totalDegree : ℝ)+1) * height P := by
  classical
  let d := P.totalDegree
  let f := (asY P).coeff i
  let g := (asY (primitiveFiber P)).coeff i
  let c := parameterContent P
  have hc : c ≠ 0 := content_eq_zero_iff.not.mpr hP
  have he : f = g * c := by
    rw [mul_comm]
    exact (congrArg (fun p : (ℤ[X])[X] => p.coeff i) (asY_content_mul_primitiveFiber P)).trans
      (coeff_C_mul _)
  by_cases hg : g = 0
  · change ‖(g.coeff j : ℂ)‖ ≤ _
    rw [hg]
    simp only [coeff_zero, Int.cast_zero, norm_zero]
    positivity
  have hf : f ≠ 0 := he.symm ▸ mul_ne_zero hg hc
  have hfd : f.natDegree ≤ d := by
    have H := (totalDegree_le_iff_row P d).mp le_rfl i hf
    change i + f.natDegree ≤ d at H
    omega
  have hgd : g.natDegree ≤ d := (natDegree_le_of_dvd ⟨c, he⟩ hf).trans hfd
  let φ := Int.castRingHom ℂ
  have hs : (f.map φ).support = f.support := support_map_of_injective _ Int.cast_injective
  have hcount : f.support.card ≤ d+1 := by
    calc
      _ ≤ (Finset.range (d+1)).card := Finset.card_le_card (fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((le_natDegree_of_mem_supp k hk).trans hfd)))
      _ = _ := Finset.card_range _
  have hcoeff (k : ℕ) (hk : k ∈ f.support) : ‖(f.map φ).coeff k‖ ≤ height P := by
    rw [coeff_map]
    change ‖(f.coeff k : ℂ)‖ ≤ height P
    have H : (f.coeff k).natAbs ≤ height P := by
      change (((asY P).coeff i).coeff k).natAbs ≤ _
      rw [coefficient_pair]
      exact Finset.le_sup (s := P.support) (f := fun m => (P.coeff m).natAbs)
        (MvPolynomial.mem_support_iff.mpr (by rw [← coefficient_pair]; exact mem_support_iff.mp hk))
    rw [Complex.norm_intCast]
    exact_mod_cast (show |f.coeff k| ≤ (height P : ℤ) by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast H)
  have hsum : (f.map φ).sum (fun _ a => ‖a‖) ≤ ((d:ℝ)+1) * height P := by
    rw [Polynomial.sum_def, hs]
    calc
      _ ≤ ∑ _k ∈ f.support, (height P : ℝ) := Finset.sum_le_sum hcoeff
      _ = (f.support.card : ℝ) * height P := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
  have hchoose : (g.natDegree.choose j : ℝ) ≤ 2^d := by
    exact_mod_cast (Nat.choose_le_two_pow g.natDegree j).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) hgd)
  change ‖(g.coeff j : ℂ)‖ ≤ _
  exact (intFactor_coeff_le f g c he hc j).trans (by
    rw [mul_assoc]
    exact mul_le_mul hchoose hsum (by rw [Polynomial.sum_def]; positivity) (by positivity))

end Hilbert326.Revised
