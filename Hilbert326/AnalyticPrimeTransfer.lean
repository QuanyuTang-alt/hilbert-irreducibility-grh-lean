module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover a sharp Chebyshev sum from finite differences of its
first Riesz integral. Nonnegativity of the coefficients supplies
the two inequalities even at a discontinuity of the sharp sum. -/

@[expose] public noncomputable section

namespace Hilbert326

open Finset

/-- The right-continuous sharp sum, including the coefficient at an integer cutoff. -/
def sharpCoefficientSum (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (⌊x⌋₊ + 1), a j

/-- For a nonnegative cutoff, the first Riesz mean multiplied by its cutoff. -/
def firstRieszIntegral (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (⌊x⌋₊ + 1), max 0 (x - j) * a j

private theorem firstRieszIntegral_eq_sum_larger (a : ℕ → ℝ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    firstRieszIntegral a x = ∑ j ∈ range (⌊y⌋₊ + 1), max 0 (x - j) * a j := by
  unfold firstRieszIntegral
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono hxy))) ?_
  intro j _ hj
  have hjx : ¬ (j : ℝ) ≤ x := by
    intro h
    exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff hx).mpr h)))
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge hjx)), zero_mul]

/-- The finite difference of the integrated Riesz sum is bounded
by the interval length times the sharp sums at its endpoints. -/
theorem firstRieszIntegral_sub_bounds (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y - x) * sharpCoefficientSum a x ≤ firstRieszIntegral a y - firstRieszIntegral a x ∧
    firstRieszIntegral a y - firstRieszIntegral a x ≤ (y - x) * sharpCoefficientSum a y := by
  let V := range (⌊y⌋₊ + 1)
  let U := range (⌊x⌋₊ + 1)
  let f (j : ℕ) := (max 0 (y - j) - max 0 (x - j)) * a j
  have huv : U ⊆ V := Finset.range_mono (Nat.succ_le_succ (Nat.floor_mono hxy))
  have hf₀ (j : ℕ) : 0 ≤ f j := mul_nonneg
    (sub_nonneg.mpr (max_le_max le_rfl (sub_le_sub_right hxy _))) (ha j)
  have heq : firstRieszIntegral a y - firstRieszIntegral a x = ∑ j ∈ V, f j := by
    rw [firstRieszIntegral_eq_sum_larger a hx hxy]
    simp only [firstRieszIntegral, f, V, sub_mul, Finset.sum_sub_distrib]
  rw [heq]
  constructor
  · calc
      _ = ∑ j ∈ U, f j := by
        simp only [sharpCoefficientSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hju : j ≤ ⌊x⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hjx : (j : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hju
        dsimp [f]
        rw [max_eq_right (sub_nonneg.mpr (hjx.trans hxy)),
          max_eq_right (sub_nonneg.mpr hjx)]
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg huv (fun j _ _ => hf₀ j)
  · simp only [sharpCoefficientSum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj => ?_)
    have hy : 0 ≤ y := hx.trans hxy
    have hjv : j ≤ ⌊y⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hjy : (j : ℝ) ≤ y := (Nat.le_floor_iff hy).mp hjv
    apply mul_le_mul_of_nonneg_right _ (ha j)
    rw [max_eq_right (sub_nonneg.mpr hjy)]
    linarith [le_max_right (0 : ℝ) (x - j)]

/-- A two-sided finite-difference bound for the centered first Riesz integral
yields a bound for the actual sharp sum. The term h/2 is the exact
difference between x and the first difference of the quadratic main term. -/
theorem sharpCoefficientSum_bound_of_rieszDifferences (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) {x h E : ℝ} (hh : 0 < h) (hhx : h ≤ x)
    (hl : |(firstRieszIntegral a x - x^2/2) -
        (firstRieszIntegral a (x-h) - (x-h)^2/2)| ≤ h*E)
    (hr : |(firstRieszIntegral a (x+h) - (x+h)^2/2) -
        (firstRieszIntegral a x - x^2/2)| ≤ h*E) :
    |sharpCoefficientSum a x - x| ≤ E + h/2 := by
  have hl' := (firstRieszIntegral_sub_bounds a ha (sub_nonneg.mpr hhx)
    (show x-h ≤ x by linarith)).2
  have hr' := (firstRieszIntegral_sub_bounds a ha (hh.trans_le hhx).le
    (show x ≤ x+h by linarith)).1
  have hleft := (abs_le.mp hl).1
  have hright := (abs_le.mp hr).2
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ hh).mp
    nlinarith only [hl', hleft]
  · apply (mul_le_mul_iff_right₀ hh).mp
    nlinarith only [hr', hright]

/-- The half-square-root step gives a symmetric difference with positive
endpoints comparable to the center. -/
theorem rieszSqrtStep_endpoints {x : ℝ} (hx : 3 ≤ x) :
    0 < Real.sqrt x / 2 ∧ x/2 ≤ x - Real.sqrt x / 2 ∧
      x + Real.sqrt x / 2 ≤ 2*x := by
  have hxp : 0 < x := by linarith
  have hxs : Real.sqrt x ≤ x :=
    (Real.sqrt_le_iff).mpr ⟨hxp.le, by nlinarith [mul_nonneg (by linarith : 0 ≤ x-1) hxp.le]⟩
  exact ⟨by positivity, by linarith, by linarith⟩

/-- The reciprocal-norm Riesz sum appearing in the Dedekind zeta formula. -/
def reciprocalRieszSum (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  firstRieszIntegral (fun j => a j / j) x

/-- The Riesz kernel in the Dedekind explicit formula weights the included
coefficient at j by x/j − 1. Ideal-norm coefficient systems vanish at zero. -/
theorem reciprocalRieszSum_eq_inclusive (a : ℕ → ℝ) (ha : a 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    reciprocalRieszSum a x = ∑ j ∈ range (⌊x⌋₊+1), a j * (x/j - 1) := by
  unfold reciprocalRieszSum firstRieszIntegral
  refine sum_congr rfl fun j hj => ?_
  by_cases hj₀ : j = 0
  · simp [hj₀, ha]
  have hjx : (j : ℝ) ≤ x := (Nat.le_floor_iff hx).mp
    (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [max_eq_right (sub_nonneg.mpr hjx)]
  field_simp [show (j : ℝ) ≠ 0 by exact_mod_cast hj₀]

/-- The sharp sum is recovered from the harmonic sum and the Riesz sum.
This identity includes the coefficient at the right endpoint. -/
theorem sharpCoefficientSum_eq_of_reciprocalRiesz (a : ℕ → ℝ) (ha : a 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    sharpCoefficientSum a x = x * sharpCoefficientSum (fun j => a j / j) x -
      reciprocalRieszSum a x := by
  rw [reciprocalRieszSum_eq_inclusive a ha hx]
  unfold sharpCoefficientSum
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj₀ : j = 0
  · simp [hj₀, ha]
  field_simp [show (j : ℝ) ≠ 0 by exact_mod_cast hj₀]
  ring

/-- The real remainder of the reciprocal-norm formula. The coefficient of
the linear term can be the Euler–Kronecker expression of a number field. -/
def reciprocalRieszRemainder (a : ℕ → ℝ) (c x : ℝ) : ℝ :=
  reciprocalRieszSum a x - (x * Real.log x + c*x)

private theorem mul_log_linearization (c : ℝ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    let F (t : ℝ) := t * Real.log t + c*t
    0 ≤ F y - F x - (Real.log x + 1 + c)*(y-x) ∧
      F y - F x - (Real.log x + 1 + c)*(y-x) ≤ (y-x)^2/x := by
  dsimp only
  have he : y * Real.log y + c*y - (x * Real.log x + c*x) -
      (Real.log x + 1 + c)*(y-x) = y * Real.log (y/x) - (y-x) := by
    rw [Real.log_div hy.ne' hx.ne']
    ring
  rw [he]
  have hl : 1 - x/y ≤ Real.log (y/x) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [show x/y = (y/x)⁻¹ by simp [inv_div], Real.log_inv] at h
    simp only [inv_div] at h
    linarith
  have hu := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have heq₁ : y*(1-x/y) = y-x := by field_simp
  have heq₂ : y*(y/x-1) = (y-x)+(y-x)^2/x := by field_simp; ring
  have h₁ := mul_le_mul_of_nonneg_left hl hy.le
  have h₂ := mul_le_mul_of_nonneg_left hu hy.le
  rw [heq₁] at h₁
  rw [heq₂] at h₂
  exact ⟨by linarith, by linarith⟩

/-- Uniform error transfer for the normalization used by the Dedekind zeta
Riesz formula. A pointwise error E₀ and a slope error E₁ cost E₀ + x E₁ + h
in the sharp sum. The linear term cancels without a bound on its coefficient. -/
theorem sharpCoefficientSum_bound_of_reciprocalRiesz (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (ha₀ : a 0 = 0) (c : ℝ) {x h E₀ E₁ : ℝ}
    (hh : 0 < h) (hhx : h < x)
    (hcenter : |reciprocalRieszRemainder a c x| ≤ E₀)
    (hleft : |reciprocalRieszRemainder a c x - reciprocalRieszRemainder a c (x-h)| ≤ h*E₁)
    (hright : |reciprocalRieszRemainder a c (x+h) - reciprocalRieszRemainder a c x| ≤ h*E₁) :
    |sharpCoefficientSum a x - x| ≤ E₀ + x*E₁ + h := by
  let H (t : ℝ) := sharpCoefficientSum (fun j => a j/j) t
  let S := Real.log x + 1 + c
  have hxp : 0 < x := hh.trans hhx
  have hlpos : 0 < x-h := sub_pos.mpr hhx
  have hrpos : 0 < x+h := by linarith
  have hw (j : ℕ) : 0 ≤ a j/(j : ℝ) := div_nonneg (ha j) (Nat.cast_nonneg j)
  have hp₁ := (firstRieszIntegral_sub_bounds _ hw hlpos.le
    (show x-h ≤ x by linarith)).2
  have hp₂ := (firstRieszIntegral_sub_bounds _ hw hxp.le (show x ≤ x+h by linarith)).1
  have hm₁ := (mul_log_linearization c hxp hlpos).2
  have hm₂ := (mul_log_linearization c hxp hrpos).2
  dsimp only at hm₁ hm₂
  have hr₁ := (abs_le.mp hleft).1
  have hr₂ := (abs_le.mp hright).2
  unfold reciprocalRieszRemainder reciprocalRieszSum at hr₁ hr₂
  have hb₁ : -h^2/x - h*E₁ ≤ h*(H x-S) := by
    have hminus : h*S - h^2/x ≤ x*Real.log x + c*x - ((x-h)*Real.log (x-h) + c*(x-h)) := by
      rw [show (x-h-x)^2/x = h^2/x by ring] at hm₁
      dsimp [S]
      nlinarith only [hm₁]
    have hdiff : h*S-h^2/x-h*E₁ ≤
        firstRieszIntegral (fun j => a j/j) x - firstRieszIntegral (fun j => a j/j) (x-h) := by
      have h := add_le_add hminus hr₁
      ring_nf at h ⊢
      exact h
    have hp : firstRieszIntegral (fun j => a j/j) x - firstRieszIntegral (fun j => a j/j) (x-h) ≤
        h*H x := by simpa only [sub_sub_cancel] using hp₁
    have hout := sub_le_sub_right (hdiff.trans hp) (h*S)
    ring_nf at hout ⊢
    exact hout
  have hb₂ : h*(H x-S) ≤ h^2/x + h*E₁ := by
    dsimp [H, S]
    have hz : (x+h-x)^2/x = h^2/x := by ring
    rw [hz] at hm₂
    nlinarith only [hp₂, hm₂, hr₂]
  have hxmul : x*(h^2/x) = h^2 := by field_simp
  have hSlope : |x*(H x-S)| ≤ x*E₁+h := by
    apply abs_le.mpr
    constructor
    · apply (mul_le_mul_iff_right₀ hh).mp
      have Hmul := mul_le_mul_of_nonneg_left hb₁ hxp.le
      rw [show -h^2/x - h*E₁ = -(h^2/x) - h*E₁ by ring, mul_sub, mul_neg, hxmul] at Hmul
      nlinarith only [Hmul]
    · apply (mul_le_mul_iff_right₀ hh).mp
      have Hmul := mul_le_mul_of_nonneg_left hb₂ hxp.le
      rw [mul_add, hxmul] at Hmul
      nlinarith only [Hmul]
  have he : sharpCoefficientSum a x - x =
      x*(H x-S) - reciprocalRieszRemainder a c x := by
    rw [sharpCoefficientSum_eq_of_reciprocalRiesz a ha₀ hxp.le]
    dsimp [H, S, reciprocalRieszRemainder]
    ring
  rw [he]
  calc
    _ ≤ |x*(H x-S)| + |reciprocalRieszRemainder a c x| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (x*(H x-S)) (-(reciprocalRieszRemainder a c x))
    _ ≤ _ := by linarith [hSlope, hcenter]

/-- The reciprocal-norm tent supported between x and 2x. -/
def dyadicTentWeight (x : ℝ) (j : ℕ) : ℝ :=
  max 0 (min (j-x) (2*x-j)) / j

theorem dyadicTentWeight_nonneg (x : ℝ) (j : ℕ) : 0 ≤ dyadicTentWeight x j :=
  div_nonneg (le_max_left _ _) (Nat.cast_nonneg _)

theorem dyadicTentWeight_le_one {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    dyadicTentWeight x j ≤ 1 := by
  by_cases h : j = 0
  · simp [h, dyadicTentWeight]
  apply (div_le_one (show (0 : ℝ) < j by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
  exact max_le (Nat.cast_nonneg j) ((min_le_left _ _).trans (sub_le_self _ hx))

theorem dyadicTentWeight_eq_zero_below {x : ℝ} {j : ℕ} (h : (j : ℝ) ≤ x) :
    dyadicTentWeight x j = 0 := by
  unfold dyadicTentWeight
  rw [max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr h)), zero_div]

theorem dyadicTentWeight_eq_zero_above {x : ℝ} {j : ℕ} (h : 2*x ≤ (j : ℝ)) :
    dyadicTentWeight x j = 0 := by
  unfold dyadicTentWeight
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h)), zero_div]

/-- The tent-weighted coefficient sum on the complete dyadic band. -/
def dyadicTentCoefficientSum (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (⌊2*x⌋₊+1), a j * dyadicTentWeight x j

private theorem second_difference_max (x t : ℝ) (_hx : 0 ≤ x) (ht : t ≤ 2*x) :
    max 0 (x-t) - 2 * max 0 (3*x/2-t) + max 0 (2*x-t) =
      max 0 (min (t-x) (2*x-t)) := by
  by_cases hl : t ≤ x
  · rw [max_eq_right (show 0 ≤ x-t by linarith), max_eq_right (show 0 ≤ 3*x/2-t by linarith),
      max_eq_right (show 0 ≤ 2*x-t by linarith),
      max_eq_left ((min_le_left _ _).trans (show t-x ≤ 0 by linarith))]
    ring
  · by_cases hm : t ≤ 3*x/2
    · rw [max_eq_left (show x-t ≤ 0 by linarith), max_eq_right (show 0 ≤ 3*x/2-t by linarith),
        max_eq_right (show 0 ≤ 2*x-t by linarith), min_eq_left (show t-x ≤ 2*x-t by linarith),
        max_eq_right (show 0 ≤ t-x by linarith)]
      ring
    · rw [max_eq_left (show x-t ≤ 0 by linarith), max_eq_left (show 3*x/2-t ≤ 0 by linarith),
        max_eq_right (show 0 ≤ 2*x-t by linarith), min_eq_right (show 2*x-t ≤ t-x by linarith),
        max_eq_right (show 0 ≤ 2*x-t by linarith)]
      ring

/-- The second finite difference of the reciprocal-norm Riesz sum is
exactly the tent-weighted coefficient sum, with zero endpoint weights. -/
theorem dyadicTentCoefficientSum_eq_riesz (a : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    dyadicTentCoefficientSum a x = reciprocalRieszSum a x -
      2 * reciprocalRieszSum a (3*x/2) + reciprocalRieszSum a (2*x) := by
  unfold reciprocalRieszSum dyadicTentCoefficientSum
  rw [firstRieszIntegral_eq_sum_larger _ hx (show x ≤ 2*x by linarith),
    firstRieszIntegral_eq_sum_larger _ (show 0 ≤ 3*x/2 by linarith)
      (show 3*x/2 ≤ 2*x by linarith)]
  unfold firstRieszIntegral
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjx : (j : ℝ) ≤ 2*x := (Nat.le_floor_iff (show 0 ≤ 2*x by linarith)).mp
    (Nat.le_of_lt_succ (mem_range.mp hj))
  unfold dyadicTentWeight
  rw [← second_difference_max x j hx hjx]
  ring

/-- The coefficient of x in the tent-weighted prime ideal main term. -/
def dyadicTentMainConstant : ℝ := 2 * Real.log 2 - 3 * Real.log (3/2)

theorem dyadicTentMainConstant_pos : 0 < dyadicTentMainConstant := by
  have he : dyadicTentMainConstant = Real.log (32/27) := by
    unfold dyadicTentMainConstant
    rw [show (32/27 : ℝ) = 2^2/(3/2)^3 by norm_num,
      Real.log_div (x := (2 : ℝ)^2) (y := (3/2 : ℝ)^3) (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]
    norm_num
  rw [he]
  exact Real.log_pos (by norm_num)

private theorem dyadicTent_second_difference_main (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (x*Real.log x + c*x) - 2*((3*x/2)*Real.log (3*x/2) + c*(3*x/2)) +
      ((2*x)*Real.log (2*x) + c*(2*x)) = x*dyadicTentMainConstant := by
  rw [show 3*x/2 = (3/2)*x by ring, Real.log_mul (by norm_num) hx.ne',
    Real.log_mul (by norm_num) hx.ne']
  unfold dyadicTentMainConstant
  ring

/-- A pointwise square-root estimate for the normalized Riesz remainder
proves the tent-weighted prime estimate directly. The second difference
cancels the additive offset, so it needs no field-uniform bound. -/
theorem dyadicTentCoefficientSum_bound_of_shiftedRiesz (a : ℕ → ℝ) (c offset : ℝ) {x E : ℝ}
    (hx : 0 < x) (hE : 0 ≤ E)
    (hR : ∀ y ∈ Set.Icc x (2*x), |reciprocalRieszRemainder a c y-offset| ≤ E * Real.sqrt y) :
    |dyadicTentCoefficientSum a x - x*dyadicTentMainConstant| ≤ 8*E*Real.sqrt x := by
  have he : dyadicTentCoefficientSum a x - x*dyadicTentMainConstant =
      (reciprocalRieszRemainder a c x-offset) - 2*(reciprocalRieszRemainder a c (3*x/2)-offset) +
        (reciprocalRieszRemainder a c (2*x)-offset) := by
    rw [dyadicTentCoefficientSum_eq_riesz a hx.le]
    unfold reciprocalRieszRemainder
    linarith only [dyadicTent_second_difference_main c hx]
  have h₁ := hR x ⟨le_rfl, by linarith⟩
  have h₂ := hR (3*x/2) ⟨by linarith, by linarith⟩
  have h₃ := hR (2*x) ⟨by linarith, le_rfl⟩
  have hs : Real.sqrt (2*x) ≤ 2*Real.sqrt x := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith only [Real.sq_sqrt hx.le, hx.le]⟩
  have hs₂ := (Real.sqrt_le_sqrt (show 3*x/2 ≤ 2*x by linarith)).trans hs
  let R (t : ℝ) := reciprocalRieszRemainder a c t-offset
  rw [he]
  calc
    _ ≤ |R x - 2*R (3*x/2)| + |R (2*x)| := abs_add_le _ _
    _ ≤ (|R x| + 2*|R (3*x/2)|) + |R (2*x)| := by
      apply add_le_add _ le_rfl
      simpa only [sub_eq_add_neg, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        using abs_add_le (R x) (-(2*R (3*x/2)))
    _ ≤ E * Real.sqrt x + 2*(E*(2*Real.sqrt x)) + E*(2*Real.sqrt x) :=
      add_le_add (add_le_add h₁ (mul_le_mul_of_nonneg_left
        (h₂.trans (mul_le_mul_of_nonneg_left hs₂ hE)) (by norm_num)))
        (h₃.trans (mul_le_mul_of_nonneg_left hs hE))
    _ = 7*E*Real.sqrt x := by ring
    _ ≤ _ := by nlinarith only [mul_nonneg hE (Real.sqrt_nonneg x)]

/-- The same tent estimate when the entire remainder has a square-root bound. -/
theorem dyadicTentCoefficientSum_bound_of_riesz (a : ℕ → ℝ) (c : ℝ) {x E : ℝ}
    (hx : 0 < x) (hE : 0 ≤ E)
    (hR : ∀ y ∈ Set.Icc x (2*x), |reciprocalRieszRemainder a c y| ≤ E * Real.sqrt y) :
    |dyadicTentCoefficientSum a x - x*dyadicTentMainConstant| ≤ 8*E*Real.sqrt x :=
  dyadicTentCoefficientSum_bound_of_shiftedRiesz a c 0 hx hE (by simpa using hR)

end Hilbert326
