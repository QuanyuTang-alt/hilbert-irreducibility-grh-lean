module

public import Hilbert326.Revised
public import Hilbert326.PrimeExtraction
public import Hilbert326.Specialization

/-! The implication from the revised counting theorem to the revised prime
corollary, with the exact powers of d, M and log(2M). -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326

/-- Extract a prime outside a uniformly small exceptional set, at the exact
scale of the revised corollary. -/
theorem extractPrime {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (M : ℝ), 1 ≤ d → (d : ℝ) ≤ M → 2 ≤ M →
      ∀ B : ℕ → Finset ℕ,
      (∀ T : ℕ, 7 ≤ T → ((B T).card : ℝ) ≤
        K * (Real.sqrt T * (d : ℝ)^2 * (M + Real.log (2 * (T : ℝ))) *
          Real.log (2 * (T : ℝ)))) →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ C * primeScale d M ∧
        ∃ T : ℕ, p ≤ T ∧ p ∉ B T := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let s : ℝ := 7 + K * 16400 / Real.log 2
  have hs7 : 7 ≤ s := le_add_of_nonneg_right (by positivity)
  have hs : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hKs : K * 16400 < s * Real.log 2 := by
    dsimp [s]
    rw [add_mul, div_mul_cancel₀ _ hl2.ne']
    linarith
  refine ⟨2 * s^8, by positivity, ?_⟩
  intro d M hd hdM hM B hB
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hM0 : 0 < M := by linarith
  let L := Real.log (2 * M)
  have hL : 1 ≤ L := by
    have h := Real.log_le_log (show (0 : ℝ) < 4 by norm_num)
      (show (4 : ℝ) ≤ 2 * M by linarith)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h
    dsimp [L]
    linarith [Real.log_two_gt_d9]
  have hL0 : 0 < L := by linarith
  let V := s^8 * primeScale d M
  let T := ⌈V⌉₊
  have hV7 : 7 ≤ V := by
    have hs8 : s ≤ s^8 := by
      simpa only [pow_one] using pow_le_pow_right₀ hs (show 1 ≤ 8 by decide)
    have hscale : (1 : ℝ) ≤ primeScale d M := by
      unfold primeScale
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1) (one_le_pow₀ (by linarith : 1 ≤ M)))
        (one_le_pow₀ hL)
    exact hs7.trans (hs8.trans (le_mul_of_one_le_right (by positivity) hscale))
  have hVT : V ≤ (T : ℝ) := Nat.le_ceil _
  have hT7 : 7 ≤ T := by exact_mod_cast hV7.trans hVT
  have hT0 : 0 < (T : ℝ) := by linarith
  have hTV : (T : ℝ) ≤ 2 * V := by
    have ht : (T : ℝ) < V + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hdom : (1 : ℝ) ≤ s * L := by nlinarith [mul_nonneg (show 0 ≤ s-1 by linarith) (show 0 ≤ L-1 by linarith)]
  have hL_s : L ≤ s * L := by simpa using mul_le_mul_of_nonneg_right hs hL0.le
  have hs_L : s ≤ s * L := le_mul_of_one_le_right hs0.le hL
  have hlogL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
  have hlogs : Real.log s ≤ s := (Real.log_le_sub_one_of_pos hs0).trans (by linarith)
  have hlogM : Real.log M ≤ L := Real.log_le_log hM0 (by linarith)
  have hlogd : Real.log (d : ℝ) ≤ L := (Real.log_le_log hd0 hdM).trans hlogM
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlogExp : Real.log (4 * V) = Real.log 4 + 8 * Real.log s +
      4 * Real.log (d : ℝ) + 2 * Real.log M + 4 * Real.log L := by
    change Real.log (4 * (s^8 * ((d : ℝ)^4 * M^2 * L^4))) = _
    rw [Real.log_mul (x := 4) (by norm_num) (by positivity),
      Real.log_mul (x := s^8) (by positivity) (by positivity),
      Real.log_mul (y := L^4) (by positivity) (by positivity),
      Real.log_mul (x := (d : ℝ)^4) (by positivity) (by positivity)]
    simp only [Real.log_pow, Nat.cast_ofNat]
    ring
  have hlogT2 : Real.log (2 * (T : ℝ)) ≤ 20 * s * L := by
    have h := Real.log_le_log (show 0 < 2 * (T : ℝ) by positivity)
      (show 2 * (T : ℝ) ≤ 4 * V by linarith)
    rw [hlogExp] at h
    linarith
  have hlogT0 : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by linarith)
  have hlogT : Real.log (T : ℝ) ≤ 20 * s * L :=
    (Real.log_le_log hT0 (by linarith : (T : ℝ) ≤ 2 * T)).trans hlogT2
  have hlog2T0 : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by linarith)
  have hLM : L ≤ 2 * M := (Real.log_le_sub_one_of_pos (show 0 < 2 * M by positivity)).trans (by linarith)
  have hsum : M + Real.log (2 * (T : ℝ)) ≤ 41 * s * M := by
    have h := mul_le_mul_of_nonneg_left hLM (show 0 ≤ 20 * s by positivity)
    have h' : M ≤ s * M := by simpa using mul_le_mul_of_nonneg_right hs hM0.le
    linarith
  have hroot : s^4 * (d : ℝ)^2 * M * L^2 ≤ Real.sqrt T := by
    have hsquare : (s^4 * (d : ℝ)^2 * M * L^2)^2 = V := by
      change _ = s^8 * ((d : ℝ)^4 * M^2 * L^4)
      ring
    rw [← Real.sqrt_sq (show 0 ≤ s^4 * (d : ℝ)^2 * M * L^2 by positivity)]
    exact Real.sqrt_le_sqrt (hsquare.trans_le hVT)
  have hmul : K * (d : ℝ)^2 * (M + Real.log (2 * (T : ℝ))) *
      Real.log (2 * (T : ℝ)) * Real.log (T : ℝ) < Real.sqrt T * Real.log 2 := calc
    _ ≤ K * (d : ℝ)^2 * (41 * s * M) * (20 * s * L) * (20 * s * L) := by gcongr
    _ = (K * 16400) * (s^3 * (d : ℝ)^2 * M * L^2) := by ring
    _ < (s * Real.log 2) * (s^3 * (d : ℝ)^2 * M * L^2) :=
      mul_lt_mul_of_pos_right hKs (by positivity)
    _ = (s^4 * (d : ℝ)^2 * M * L^2) * Real.log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hroot hl2.le
  have hcount : ((B T).card : ℝ) * Real.log (T : ℝ) < (T : ℝ) * Real.log 2 := calc
    _ ≤ (K * (Real.sqrt T * (d : ℝ)^2 * (M + Real.log (2 * (T : ℝ))) *
        Real.log (2 * (T : ℝ)))) * Real.log (T : ℝ) :=
      mul_le_mul_of_nonneg_right (hB T hT7) hlogT0
    _ = Real.sqrt T * (K * (d : ℝ)^2 * (M + Real.log (2 * (T : ℝ))) *
        Real.log (2 * (T : ℝ)) * Real.log (T : ℝ)) := by ring
    _ < Real.sqrt T * (Real.sqrt T * Real.log 2) :=
      mul_lt_mul_of_pos_left hmul (Real.sqrt_pos.2 hT0)
    _ = _ := by rw [← mul_assoc, Real.mul_self_sqrt hT0.le]
  obtain ⟨p, hp, hn⟩ := exists_prime_outside_of_card_log_lt T (B T) hT7 hcount
  rcases Nat.mem_primesLE.mp hp with ⟨hle, hprime⟩
  refine ⟨p, hprime, ?_, T, hle, hn⟩
  calc
    (p : ℝ) ≤ (T : ℝ) := by exact_mod_cast hle
    _ ≤ 2 * V := hTV
    _ = (2 * s^8) * primeScale d M := by dsimp [V]; ring

/-- The revised prime corollary follows from the exact revised exception bound. -/
theorem prime_of_exceptional (h : ExceptionalStatement) : PrimeStatement := by
  classical
  obtain ⟨K, hK, hBound⟩ := h
  obtain ⟨C, hC, hPrime⟩ := extractPrime hK.le
  refine ⟨C, hC, fun P hY hI hGRH => ?_⟩
  have hP : P ≠ 0 := by
    intro he
    apply hI.ne_zero
    simp [he, genericFiber, asY]
  have hH : (1 : ℝ) ≤ height P := by
    exact_mod_cast (show 1 ≤ height P from height_pos P hP)
  have hLog : 0 ≤ Real.log (2 * (height P : ℝ)) := Real.log_nonneg (by linarith)
  have hd : 1 ≤ P.totalDegree := by
    by_contra! hn
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by omega : P.totalDegree = 0)
    have hy0 : yDegree (MvPolynomial.C (P.coeff 0)) = 0 := by
      unfold yDegree asY
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      simp [MvPolynomial.algebraMap_eq]
    rw [hc, hy0] at hY
    omega
  have hM : 2 ≤ complexity P := by
    unfold complexity
    linarith [Nat.cast_nonneg (α := ℝ) P.totalDegree]
  have hdM : (P.totalDegree : ℝ) ≤ complexity P := by unfold complexity; linarith
  obtain ⟨p, hp, hpC, T, hpT, hpB⟩ := hPrime P.totalDegree (complexity P) hd hdM hM
    (failures P) (fun T hT => hBound P hY hI hGRH T (by omega))
  refine ⟨p, hp, hpC, ?_⟩
  by_contra hn
  exact hpB (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpT⟩, hn⟩)

end Hilbert326.Revised
