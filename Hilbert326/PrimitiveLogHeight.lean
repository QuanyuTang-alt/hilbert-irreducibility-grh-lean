module

public import Hilbert326.PrimitiveHeight

/-! Numerical logarithmic form of the primitive-part bound. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

/-- If every coefficient is bounded as above, the height of the primitive part
is bounded by the same uniform quantity. -/
theorem primitiveFiber_height_le (P : Bivariate) (hP : asY P ≠ 0) :
    (height (primitiveFiber P) : ℝ) ≤ 2^P.totalDegree * ((P.totalDegree:ℝ)+1) * height P := by
  classical
  unfold height at ⊢
  let F := primitiveFiber P
  let B : ℝ := 2^P.totalDegree * ((P.totalDegree:ℝ)+1) * height P
  have h (s : Fin 2 →₀ ℕ) : ((F.coeff s).natAbs : ℝ) ≤ B := by
    have hh := primitiveFiber_coeff_bound P hP (s 0) (s 1)
    have hs : (Finsupp.single (0 : Fin 1) (s 1)).cons (s 0) = s := by
      ext i
      fin_cases i
      · simp [Finsupp.cons_zero]
      · change ((Finsupp.single (0 : Fin 1) (s 1)).cons (s 0)) (Fin.succ 0) = s 1
        rw [Finsupp.cons_succ, Finsupp.single_eq_same]
    rw [coefficient_pair, hs, Complex.norm_intCast] at hh
    have hc : ((F.coeff s).natAbs : ℝ) = |(F.coeff s : ℝ)| := by
      have hi : ((F.coeff s).natAbs : ℤ) = |F.coeff s| := (Int.abs_eq_natAbs _).symm
      rw [← Int.cast_natCast, hi, Int.cast_abs]
    exact hc ▸ hh
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb : F.support.sup (fun s => (F.coeff s).natAbs) ≤ ⌊B⌋₊ := by
    apply Finset.sup_le
    intro s _
    exact Nat.le_floor (h s)
  exact (Nat.cast_le.mpr hb).trans (Nat.floor_le hB)

theorem primitiveFiber_logHeight_le (P : Bivariate) (hP : asY P ≠ 0) :
    Real.log (2*(height (primitiveFiber P) : ℝ)) ≤ 2 * complexity P := by
  have hF : primitiveFiber P ≠ 0 := by
    intro hz
    have h := (asY P).primPart_ne_zero
    rw [← asY_primitiveFiber, hz] at h
    exact h (by simp [asY])
  have hP' : P ≠ 0 := by intro hz; exact hP (by simp [hz, asY])
  have hH : (0:ℝ) < height P := by exact_mod_cast height_pos P hP'
  have hHF : (0:ℝ) < height (primitiveFiber P) := by exact_mod_cast height_pos _ hF
  have hbound := primitiveFiber_height_le P hP
  have h := Real.log_le_log (by positivity : 0 < 2*(height (primitiveFiber P) : ℝ))
    (mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 2))
  rw [show 2 * (2^P.totalDegree * ((P.totalDegree:ℝ)+1) * height P) =
    (2^P.totalDegree) * ((P.totalDegree:ℝ)+1) * (2 * height P) by ring,
    Real.log_mul (x := 2^P.totalDegree * ((P.totalDegree:ℝ)+1)) (y := 2 * height P)
      (by positivity) (by positivity),
    Real.log_mul (x := 2^P.totalDegree) (y := (P.totalDegree:ℝ)+1) (by positivity) (by positivity),
    Real.log_pow] at h
  have hlog : Real.log ((P.totalDegree:ℝ)+1) ≤ P.totalDegree := by
    simpa using Real.log_le_sub_one_of_pos (show (0:ℝ) < (P.totalDegree:ℝ)+1 by positivity)
  have h2 : Real.log 2 ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh
    exact hh
  have hH₁ : 0 ≤ Real.log (2*(height P : ℝ)) := by
    apply Real.log_nonneg
    have hh : (1:ℝ) ≤ height P := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (height_pos P hP'))
    linarith
  unfold complexity
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ P.totalDegree by positivity)]

end Hilbert326.Revised
