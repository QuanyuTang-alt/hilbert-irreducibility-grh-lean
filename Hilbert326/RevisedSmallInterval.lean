module

public import Hilbert326.Revised

/-! The small-interval argument in the proof of `thm:main`. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326

/-- The desired exception estimate holds for the entire small-T range of the
manuscript, using only the trivial counting bound. -/
theorem small_interval (P : Bivariate) (T : ℕ) (hT : 1 ≤ T)
    (hd : 1 ≤ P.totalDegree) (hM : 2 ≤ complexity P)
    (hsmall : T ≤ max 12 (4 * P.totalDegree ^ 2)) :
    ((failures P T).card : ℝ) ≤ 4 * exceptionScale P T := by
  classical
  let d : ℝ := P.totalDegree
  let M := complexity P
  let L := Real.log (2 * (T : ℝ))
  have hd1 : 1 ≤ d := by dsimp [d]; exact_mod_cast hd
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) ≤ T := by positivity
  have hL : (1/2 : ℝ) ≤ L := by
    have h := Real.log_le_log (show (0 : ℝ) < 2 by norm_num)
      (show (2 : ℝ) ≤ 2 * (T : ℝ) by linarith)
    linarith [Real.log_two_gt_d9]
  have hL0 : 0 ≤ L := by linarith
  have hd2 : d ≤ d^2 := by nlinarith [mul_nonneg (show 0 ≤ d-1 by linarith) (show 0 ≤ d by linarith)]
  have hSQ : Real.sqrt (T : ℝ) ≤ 4 * d := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by linarith, ?_⟩
    rcases le_max_iff.1 hsmall with h | h
    · have h12 : (T : ℝ) ≤ 12 := by exact_mod_cast h
      nlinarith [sq_nonneg (d-1)]
    · have h4 : (T : ℝ) ≤ 4 * d^2 := by dsimp [d]; exact_mod_cast h
      nlinarith [sq_nonneg d]
  have hML : 1 ≤ (M + L) * L := by
    have h2 : 2 ≤ M + L := by dsimp [M]; linarith
    have h := mul_le_mul h2 hL (by norm_num) (by linarith)
    linarith
  have hCount : (failures P T).card ≤ T := by
    have h := Finset.card_filter_le (Finset.Icc 1 T) (fun (t : ℕ) => ¬ Good P (t : ℤ))
    simpa [failures] using h
  have hs : 4*d ≤ 4*d^2 * ((M+L)*L) :=
    (mul_le_mul_of_nonneg_left hd2 (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) hML)
  calc
    ((failures P T).card : ℝ) ≤ T := by exact_mod_cast hCount
    _ = Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) := (Real.mul_self_sqrt hT0).symm
    _ ≤ Real.sqrt (T : ℝ) * (4*d^2 * ((M+L)*L)) :=
      mul_le_mul_of_nonneg_left (hSQ.trans hs) (Real.sqrt_nonneg _)
    _ = 4 * exceptionScale P T := by unfold exceptionScale; dsimp [d, M, L]; ring

end Hilbert326.Revised
