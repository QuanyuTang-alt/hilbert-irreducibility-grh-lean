module

public import Hilbert326.Statement

/-! The final Chebyshev argument, independently of the estimates on number fields.
The exception estimate remains a premise of this *lemma*, not of the target theorem. -/

public noncomputable section

namespace Hilbert326

open Finset

theorem exists_prime_outside_of_card_log_lt (T : ℕ) (B : Finset ℕ) (hT : 7 ≤ T)
    (hB : (B.card : ℝ) * Real.log T < (T : ℝ) * Real.log 2) :
    ∃ p ∈ T.primesLE, p ∉ B := by
  classical
  by_contra! h
  have hsub : T.primesLE ⊆ B := h
  have hc : (T.primeCounting : ℝ) ≤ (B.card : ℝ) := by
    exact_mod_cast (Nat.primesLE_card_eq_primeCounting T) ▸ card_le_card hsub
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (show 1 ≤ T by omega))
  exact (not_lt_of_ge ((Chebyshev.psi_ge_of_seven_le hT).trans
    ((Chebyshev.psi_le_primeCounting_mul_log T).trans
      (mul_le_mul_of_nonneg_right hc hlog)))) hB

/-- A uniform exception bound with the sixth power implies a uniform prime
witness with the thirteenth power, including preservation of the Y-degree
whenever `B` is the actual bad set. -/
theorem primeFromExceptionalBound {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 1 ≤ M → ∀ B : ℕ → Finset ℕ,
      (∀ T : ℕ, 7 ≤ T → ((B T).card : ℝ) ≤
        K * Real.sqrt T * (M + Real.log (2 * (T : ℝ))) ^ 6) →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ C * M ^ 13 ∧
        ∃ T : ℕ, p ≤ T ∧ p ∉ B T := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let s : ℝ := 7 + K * 57 ^ 7 / Real.log 2
  have hs7 : 7 ≤ s := le_add_of_nonneg_right (by positivity)
  have hs : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hslog : K * 57 ^ 7 < s ^ 7 * Real.log 2 := by
    have h1 : s ≤ s ^ 7 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hs (show 1 ≤ 7 by decide))
    have hh : K * 57 ^ 7 < s * Real.log 2 := by
      dsimp [s]
      rw [add_mul, div_mul_cancel₀ _ hl2.ne']
      linarith
    exact hh.trans_le (mul_le_mul_of_nonneg_right h1 hl2.le)
  refine ⟨2 * s ^ 28, by positivity, ?_⟩
  intro M hM B hB
  let V : ℝ := s ^ 28 * M ^ 13
  let T : ℕ := ⌈V⌉₊
  have hM0 : 0 < M := by linarith
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hsPow : s ≤ s ^ 28 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hs (show 1 ≤ 28 by decide))
  have hMpow : 1 ≤ M ^ 13 := one_le_pow₀ hM
  have hV7 : 7 ≤ V := hs7.trans (hsPow.trans (le_mul_of_one_le_right (by positivity) hMpow))
  have hVT : V ≤ (T : ℝ) := Nat.le_ceil _
  have hT7 : 7 ≤ T := by exact_mod_cast hV7.trans hVT
  have hT0 : 0 < (T : ℝ) := by linarith
  have hTV : (T : ℝ) ≤ 2 * V := by
    have ht : (T : ℝ) < V + 1 := Nat.ceil_lt_add_one hV0
    linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hlog2T : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by linarith)
  have hMsq : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0.le
  have hsqrt1 : 1 ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hM
  have hsqrtM : Real.sqrt M ≤ M := by
    calc
      Real.sqrt M ≤ Real.sqrt M * Real.sqrt M :=
        le_mul_of_one_le_right (by positivity) hsqrt1
      _ = M := by simpa [pow_two] using hMsq
  have hlogM : Real.log M ≤ 2 * Real.sqrt M := by
    have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hM0)
    have he : Real.log M = 2 * Real.log (Real.sqrt M) := by
      conv_lhs => rw [← hMsq, Real.log_pow]
      norm_num
    linarith
  have hlog_s : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    linarith
  have hlogs : Real.log (2 * (T : ℝ)) ≤ 56 * s * Real.sqrt M := by
    have h := Real.log_le_log (show 0 < 2 * (T : ℝ) by positivity)
      (show 2 * (T : ℝ) ≤ 4 * V by linarith)
    have hExpand : Real.log (4 * V) = Real.log 4 +
        28 * Real.log s + 13 * Real.log M := by
      dsimp [V]
      rw [Real.log_mul (x := 4) (by norm_num) (by positivity),
        Real.log_mul (x := s ^ 28) (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      ring
    rw [hExpand] at h
    have ha : 2 ≤ 2 * s * Real.sqrt M := by
      have hm := mul_le_mul hs hsqrt1 (by norm_num) hs0.le
      nlinarith
    have hb : 28 * s ≤ 28 * s * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsqrt1
    have hc : 26 * Real.sqrt M ≤ 26 * s * Real.sqrt M := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hlogT' : Real.log T ≤ 57 * s * Real.sqrt M := by
    have h := Real.log_le_log hT0 (show (T : ℝ) ≤ 2 * (T : ℝ) by linarith)
    have hx : 0 ≤ s * Real.sqrt M := by positivity
    linarith
  have hsum : M + Real.log (2 * (T : ℝ)) ≤ 57 * s * M := by
    have h := mul_le_mul_of_nonneg_left hsqrtM (show 0 ≤ 56 * s by positivity)
    have h' : M ≤ s * M := by simpa using mul_le_mul_of_nonneg_right hs hM0.le
    linarith
  have hsqrtV : s ^ 14 * M ^ 6 * Real.sqrt M ≤ Real.sqrt T := by
    have hh : (s ^ 14 * M ^ 6 * Real.sqrt M) ^ 2 = V := by
      calc
        _ = s ^ 28 * M ^ 12 * (Real.sqrt M ^ 2) := by ring
        _ = V := by rw [hMsq]; dsimp [V]; ring
    rw [← Real.sqrt_sq (show 0 ≤ s ^ 14 * M ^ 6 * Real.sqrt M by positivity)]
    exact Real.sqrt_le_sqrt (hh.trans_le hVT)
  have hmul : K * (M + Real.log (2 * (T : ℝ))) ^ 6 * Real.log T <
      Real.sqrt T * Real.log 2 := calc
    _ ≤ K * (57 * s * M) ^ 6 * (57 * s * Real.sqrt M) := by
      gcongr
    _ = (K * 57 ^ 7) * (s ^ 7 * M ^ 6 * Real.sqrt M) := by ring
    _ < (s ^ 7 * Real.log 2) * (s ^ 7 * M ^ 6 * Real.sqrt M) :=
      mul_lt_mul_of_pos_right hslog (by positivity)
    _ = (s ^ 14 * M ^ 6 * Real.sqrt M) * Real.log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsqrtV hl2.le
  have hcount : ((B T).card : ℝ) * Real.log T < (T : ℝ) * Real.log 2 := calc
    _ ≤ (K * Real.sqrt T * (M + Real.log (2 * (T : ℝ))) ^ 6) * Real.log T :=
      mul_le_mul_of_nonneg_right (hB T hT7) hlogT
    _ = Real.sqrt T * (K * (M + Real.log (2 * (T : ℝ))) ^ 6 * Real.log T) := by ring
    _ < Real.sqrt T * (Real.sqrt T * Real.log 2) :=
      mul_lt_mul_of_pos_left hmul (Real.sqrt_pos.2 hT0)
    _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt hT0.le]
  obtain ⟨p, hp, hn⟩ := exists_prime_outside_of_card_log_lt T (B T) hT7 hcount
  rcases Nat.mem_primesLE.mp hp with ⟨hle, hprime⟩
  refine ⟨p, hprime, ?_, T, hle, hn⟩
  calc
    (p : ℝ) ≤ (T : ℝ) := by exact_mod_cast hle
    _ ≤ 2 * V := hTV
    _ = (2 * s ^ 28) * M ^ 13 := by dsimp [V]; ring

end Hilbert326
