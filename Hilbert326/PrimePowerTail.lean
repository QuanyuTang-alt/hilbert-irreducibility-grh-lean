module

public import Hilbert326.PrimeIdeals

/-! Elementary estimates for the higher prime-power contribution. The sums here
are over actual prime ideals of a number field, not an assumed analytic input. -/

@[expose] public noncomputable section

namespace Hilbert326

open NumberField Ideal Finset

/-- The nonzero prime ideals above the rational prime `p`. -/
def primeIdealsAbove (K : Type) [Field K] [NumberField K] (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)

theorem primeIdealsAbove_mem {K : Type} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) {Q : Ideal (𝓞 K)} (hQ : Q ∈ primeIdealsAbove K p) :
    Q.IsPrime ∧ Q.LiesOver (Ideal.span {(p : ℤ)}) := by
  let : Fact p.Prime := ⟨hp⟩
  apply (IsDedekindDomain.mem_primesOverFinset_iff _ _).mp hQ
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact_mod_cast hp.ne_zero

theorem primeIdealsAbove_card_le (K : Type) [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) : (primeIdealsAbove K p).card ≤ Module.finrank ℚ K := by
  letI : Fact p.Prime := ⟨hp⟩
  apply Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K
  rw [ne_eq, Ideal.span_singleton_eq_bot]
  exact_mod_cast hp.ne_zero

variable {K : Type} [Field K] [NumberField K]

/-- All powers of one prime ideal up to `N`, with their logarithmic weight. -/
def primeIdealPowerWeight (Q : Ideal (𝓞 K)) (N : ℕ) : ℝ :=
  (Nat.log Q.absNorm N : ℝ) * Real.log (Q.absNorm : ℝ)

/-- For any integral ideal with norm at least two, its complete prime-power
weight is at most `log N`. -/
theorem primeIdealPowerWeight_le {K : Type} [Field K] [NumberField K]
    (Q : Ideal (𝓞 K)) {N : ℕ} (hN : 0 < N) (hQ : 2 ≤ Q.absNorm) :
    primeIdealPowerWeight Q N ≤ Real.log (N : ℝ) := by
  apply Real.le_log_of_pow_le (by exact_mod_cast (show 0 < Q.absNorm by omega))
  exact_mod_cast Nat.pow_log_le_self Q.absNorm hN.ne'

/-- The rational prime under an actual prime ideal is no larger than its norm. -/
theorem prime_le_norm {K : Type} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) {Q : Ideal (𝓞 K)} (hQ : Q ∈ primeIdealsAbove K p) :
    p ≤ Q.absNorm := by
  obtain ⟨hprime, hover⟩ := primeIdealsAbove_mem hp hQ
  letI := hprime
  letI := hover
  rw [← Q.pow_inertiaDeg p]
  exact Nat.le_self_pow (Q.inertiaDeg_pos ℤ).ne' p

/-- Summing all prime powers above one rational prime costs at most
`[K:ℚ] log N`. -/
theorem primeIdealsAbove_powerWeight_le (K : Type) [Field K] [NumberField K]
    {p N : ℕ} (hp : p.Prime) (hN : 0 < N) :
    (∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q N) ≤
      (Module.finrank ℚ K : ℝ) * Real.log (N : ℝ) := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc
    _ ≤ ∑ _Q ∈ primeIdealsAbove K p, Real.log (N : ℝ) := by
      apply Finset.sum_le_sum
      intro Q hQ
      exact primeIdealPowerWeight_le Q hN (hp.two_le.trans (prime_le_norm hp hQ))
    _ = ((primeIdealsAbove K p).card : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast primeIdealsAbove_card_le K hp) hlog

/-- A higher rational-prime power below `N` has base at most `sqrt N`. -/
theorem higherPrimePower_base_le_sqrt {p k N : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hpow : p ^ k ≤ N) :
    (p : ℝ) ≤ Real.sqrt N := by
  apply (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
  have h : p ^ 2 ≤ N := (Nat.pow_le_pow_right hp.one_le hk).trans hpow
  exact_mod_cast h

/-- The total prime-power weight of the actual prime ideals above small rational
primes; this dominates all higher-power contributions. -/
def smallPrimeIdealPowerWeight (K : Type) [Field K] [NumberField K] (N : ℕ) : ℝ :=
  ∑ p ∈ (⌊Real.sqrt N⌋₊).primesLE, ∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q N

theorem smallPrimeIdealPowerWeight_le (K : Type) [Field K] [NumberField K]
    {N : ℕ} (hN : 0 < N) :
    smallPrimeIdealPowerWeight K N ≤ (Module.finrank ℚ K : ℝ) * Real.sqrt N *
      Real.log (N : ℝ) := by
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hc : (((⌊Real.sqrt N⌋₊).primesLE).card : ℝ) ≤ Real.sqrt N := by
    have hcard : (⌊Real.sqrt N⌋₊).primesLE.card ≤ ⌊Real.sqrt N⌋₊ := by
      rw [Nat.primesLE_eq_filter_Ioc_zero]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have hc' : (((⌊Real.sqrt N⌋₊).primesLE).card : ℝ) ≤ (⌊Real.sqrt N⌋₊ : ℝ) := by
      exact_mod_cast hcard
    exact hc'.trans (Nat.floor_le (Real.sqrt_nonneg _))
  calc
    smallPrimeIdealPowerWeight K N ≤ ∑ _p ∈ (⌊Real.sqrt N⌋₊).primesLE,
        (Module.finrank ℚ K : ℝ) * Real.log (N : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      exact primeIdealsAbove_powerWeight_le K (Nat.prime_of_mem_primesLE hp) hN
    _ = (((⌊Real.sqrt N⌋₊).primesLE).card : ℝ) *
        ((Module.finrank ℚ K : ℝ) * Real.log (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_right hc
        (mul_nonneg (Nat.cast_nonneg (Module.finrank ℚ K)) hlog)
      nlinarith

/-- The norm-p ideals are exactly the norm-p subfamily above p. -/
theorem degreeOneCount_eq_filter_card (K : Type) [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    degreeOneCount K p = ((primeIdealsAbove K p).filter fun Q => Q.absNorm = p).card := by
  classical
  let s := (primeIdealsAbove K p).filter fun Q => Q.absNorm = p
  have hs : ∀ Q : Ideal (𝓞 K), Q ∈ s ↔ Q.absNorm = p := by
    intro Q
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      refine Finset.mem_filter.mpr ⟨?_, h⟩
      have hP : Ideal.span {(p : ℤ)} ≠ ⊥ := by
        rw [ne_eq, Ideal.span_singleton_eq_bot]
        exact_mod_cast hp.ne_zero
      let : Fact p.Prime := ⟨hp⟩
      exact (IsDedekindDomain.mem_primesOverFinset_iff hP _).mpr
        ⟨prime_of_norm_eq_prime hp h, liesOver_of_norm_eq_prime hp h⟩
  letI := Fintype.subtype s hs
  unfold degreeOneCount
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_of_subtype s hs

/-- Above a rational prime larger than sqrt N, an ideal norm below N must be p. -/
theorem norm_eq_prime_of_large_base {K : Type} [Field K] [NumberField K]
    {p N : ℕ} (hp : p.Prime) (hlarge : Real.sqrt N < (p : ℝ))
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ primeIdealsAbove K p) (hQN : Q.absNorm ≤ N) :
    Q.absNorm = p := by
  obtain ⟨hprime, hover⟩ := primeIdealsAbove_mem hp hQ
  let := hprime
  let := hover
  have hpos := Q.inertiaDeg_pos ℤ
  have hf : Q.inertiaDeg ℤ = 1 := by
    by_contra hne
    have hk : 2 ≤ Q.inertiaDeg ℤ := by omega
    have hpow : p ^ Q.inertiaDeg ℤ ≤ N := by rwa [Q.pow_inertiaDeg p]
    exact (not_le_of_gt hlarge) (higherPrimePower_base_le_sqrt hp hk hpow)
  rw [← Q.pow_inertiaDeg p, hf, pow_one]

/-- For a rational prime beyond sqrt N, all prime powers reduce to degree-one
prime ideals with first exponent. -/
theorem primeIdealPowerWeight_large_base {K : Type} [Field K] [NumberField K]
    {p N : ℕ} (hp : p.Prime) (hpN : p ≤ N) (hlarge : Real.sqrt N < (p : ℝ))
    {Q : Ideal (𝓞 K)} (hQ : Q ∈ primeIdealsAbove K p) :
    primeIdealPowerWeight Q N = if Q.absNorm = p then Real.log (p : ℝ) else 0 := by
  by_cases he : Q.absNorm = p
  · rw [if_pos he, primeIdealPowerWeight, he]
    have hs : N < p * p := by
      have h := (Real.sqrt_lt (Nat.cast_nonneg N) (Nat.cast_nonneg p)).mp hlarge
      simpa only [pow_two] using (show N < p ^ 2 by exact_mod_cast h)
    rw [(Nat.log_eq_one_iff).mpr ⟨hs, hp.one_lt, hpN⟩, Nat.cast_one, one_mul]
  · rw [if_neg he, primeIdealPowerWeight]
    have hQN : N < Q.absNorm := by
      by_contra h
      exact he (norm_eq_prime_of_large_base hp hlarge hQ (by omega))
    rw [Nat.log_eq_zero_iff.mpr (Or.inl hQN), Nat.cast_zero, zero_mul]

/-- At large rational primes the full prime-power sum is exactly a_K(p) log p. -/
theorem primeIdealsAbove_weight_large_base (K : Type) [Field K] [NumberField K]
    {p N : ℕ} (hp : p.Prime) (hpN : p ≤ N) (hlarge : Real.sqrt N < (p : ℝ)) :
    (∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q N) =
      (degreeOneCount K p : ℝ) * Real.log (p : ℝ) := by
  classical
  calc
    _ = ∑ Q ∈ primeIdealsAbove K p, if Q.absNorm = p then Real.log (p : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro Q hQ
      exact primeIdealPowerWeight_large_base hp hpN hlarge hQ
    _ = ∑ _Q ∈ (primeIdealsAbove K p).filter (fun Q => Q.absNorm = p), Real.log (p : ℝ) := by
      rw [Finset.sum_filter]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, degreeOneCount_eq_filter_card K hp]

/-- The rational-prime expansion of the number-field Chebyshev function. -/
def numberFieldPsi (K : Type) [Field K] [NumberField K] (N : ℕ) : ℝ :=
  ∑ p ∈ N.primesLE, ∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q N

/-- The degree-one part of the number-field Chebyshev function. -/
def numberFieldTheta (K : Type) [Field K] [NumberField K] (N : ℕ) : ℝ :=
  ∑ p ∈ N.primesLE, (degreeOneCount K p : ℝ) * Real.log (p : ℝ)

/-- The degree-one part is bounded by the full prime-power weight, prime by prime. -/
theorem degreeOneWeight_le_powerWeight (K : Type) [Field K] [NumberField K]
    {p N : ℕ} (hp : p.Prime) (hpN : p ≤ N) :
    (degreeOneCount K p : ℝ) * Real.log (p : ℝ) ≤
      ∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q N := by
  classical
  rw [degreeOneCount_eq_filter_card K hp, ← nsmul_eq_mul, ← Finset.sum_const]
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro Q hQ
  by_cases he : Q.absNorm = p
  · rw [if_pos he, primeIdealPowerWeight, he]
    have hk : 1 ≤ Nat.log p N := Nat.log_pos hp.one_lt hpN
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_le)
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (Nat.log p N : ℝ) by exact_mod_cast hk) hlog
    simpa using h
  · rw [if_neg he, primeIdealPowerWeight]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
      exact_mod_cast hp.one_le.trans (prime_le_norm hp hQ)))

/-- The actual higher-power remainder is nonnegative and has a uniform
square-root bound. This is an elementary theorem, independent of GRH. -/
theorem numberFieldPsi_sub_theta (K : Type) [Field K] [NumberField K]
    {N : ℕ} (hN : 0 < N) :
    0 ≤ numberFieldPsi K N - numberFieldTheta K N ∧
      numberFieldPsi K N - numberFieldTheta K N ≤
        (Module.finrank ℚ K : ℝ) * Real.sqrt N * Real.log (N : ℝ) := by
  classical
  let W (p : ℕ) := (∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q N) -
    (degreeOneCount K p : ℝ) * Real.log (p : ℝ)
  have hW (p : ℕ) (hp : p ∈ N.primesLE) : 0 ≤ W p := by
    exact sub_nonneg.mpr (degreeOneWeight_le_powerWeight K
      (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp))
  have he : numberFieldPsi K N - numberFieldTheta K N = ∑ p ∈ N.primesLE, W p := by
    rw [numberFieldPsi, numberFieldTheta, ← Finset.sum_sub_distrib]
  refine ⟨he ▸ Finset.sum_nonneg hW, ?_⟩
  rw [he]
  have hsplit : (∑ p ∈ N.primesLE, W p) =
      ∑ p ∈ N.primesLE.filter (fun (p : ℕ) => (p : ℝ) ≤ Real.sqrt N), W p := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have hlarge : Real.sqrt N < (p : ℝ) := by
      have : ¬ (p : ℝ) ≤ Real.sqrt N := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
      exact lt_of_not_ge this
    exact sub_eq_zero.mpr (primeIdealsAbove_weight_large_base K
      (Nat.prime_of_mem_primesLE hp) (Nat.le_of_mem_primesLE hp) hlarge)
  rw [hsplit]
  calc
    _ ≤ ∑ p ∈ N.primesLE.filter (fun (p : ℕ) => (p : ℝ) ≤ Real.sqrt N),
        ∑ Q ∈ primeIdealsAbove K p, primeIdealPowerWeight Q N := by
      apply Finset.sum_le_sum
      intro p hp
      exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
        exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).one_le)))
    _ ≤ smallPrimeIdealPowerWeight K N := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp, hps⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hps,
          Nat.prime_of_mem_primesLE hp⟩
      · intro p hp _
        apply Finset.sum_nonneg
        intro Q hQ
        unfold primeIdealPowerWeight
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
          exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le.trans
            (prime_le_norm (Nat.prime_of_mem_primesLE hp) hQ)))
    _ ≤ _ := smallPrimeIdealPowerWeight_le K hN

/-- The logarithmic exponent formula is exactly the sum over positive exponents
whose norm power lies below the given cutoff. -/
theorem primeIdealPowerWeight_eq_sum {K : Type} [Field K] [NumberField K]
    (Q : Ideal (𝓞 K)) {N : ℕ} (hN : 0 < N) (hQ : 2 ≤ Q.absNorm) :
    primeIdealPowerWeight Q N =
      ∑ j ∈ (Finset.Icc 1 N).filter (fun j => Q.absNorm ^ j ≤ N), Real.log (Q.absNorm : ℝ) := by
  classical
  have hs : (Finset.Icc 1 N).filter (fun j => Q.absNorm ^ j ≤ N) =
      Finset.Icc 1 (Nat.log Q.absNorm N) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hj, _⟩, hpow⟩
      exact ⟨hj, Nat.le_log_of_pow_le (by omega) hpow⟩
    · rintro ⟨hj, hlog⟩
      have hpow := (Nat.le_log_iff_pow_le (by omega) hN.ne').mp hlog
      have hjQ : j ≤ Q.absNorm ^ j := by
        clear hj hlog hpow
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ]
          have hpos : 1 ≤ Q.absNorm ^ j := Nat.one_le_pow _ _ (by omega)
          nlinarith
      exact ⟨⟨hj, hjQ.trans hpow⟩, hpow⟩
  rw [hs, Finset.sum_const, nsmul_eq_mul]
  simp [primeIdealPowerWeight]

/-- The degree-one rational-prime band is exactly the difference of the two
actual degree-one counting functions at the floor cutoffs. -/
theorem degreeOnePrimeSum_eq_theta_sub (K : Type) [Field K] [NumberField K]
    {x : ℝ} (hx : 0 ≤ x) :
    degreeOnePrimeSum K x = numberFieldTheta K ⌊2 * x⌋₊ - numberFieldTheta K ⌊x⌋₊ := by
  classical
  let A := (⌊2 * x⌋₊).primesLE
  let B := (⌊x⌋₊).primesLE
  let w (p : ℕ) := (degreeOneCount K p : ℝ) * Real.log (p : ℝ)
  have hAB : B ⊆ A := Nat.primesLE_mono (Nat.floor_mono (by linarith))
  have hfilter : A.filter (fun (p : ℕ) => ¬ x < (p : ℝ)) = B := by
    ext p
    simp only [Finset.mem_filter, not_lt]
    change (p ∈ A ∧ (p : ℝ) ≤ x) ↔ p ∈ B
    constructor
    · rintro ⟨hp, hpx⟩
      exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hx).mpr hpx, Nat.prime_of_mem_primesLE hp⟩
    · intro hp
      exact ⟨hAB hp, (Nat.le_floor_iff hx).mp (Nat.le_of_mem_primesLE hp)⟩
  have h := Finset.sum_filter_add_sum_filter_not A (fun (p : ℕ) => x < (p : ℝ)) w
  rw [hfilter] at h
  change (∑ p ∈ A.filter (fun (p : ℕ) => x < (p : ℝ)), w p) =
    (∑ p ∈ A, w p) - ∑ p ∈ B, w p
  linarith

/-- A prime ideal has a unique rational-prime base. -/
theorem primeIdeal_under_eq {K : Type} [Field K] [NumberField K] {p : ℕ}
    (hp : p.Prime) {Q : Ideal (𝓞 K)} (hQ : Q ∈ primeIdealsAbove K p) :
    (Q.under ℤ).absNorm = p := by
  obtain ⟨hprime, hover⟩ := primeIdealsAbove_mem hp hQ
  let := hover
  rw [← Q.over_def (Ideal.span {(p : ℤ)}), Ideal.absNorm_span_natCast]
  simp

/-- Prime ideals above different rational primes are disjoint. -/
theorem primeIdealsAbove_disjoint (K : Type) [Field K] [NumberField K]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Disjoint (primeIdealsAbove K p) (primeIdealsAbove K q) := by
  apply Finset.disjoint_left.mpr
  intro Q hQp hQq
  exact hne ((primeIdeal_under_eq hp hQp).symm.trans (primeIdeal_under_eq hq hQq))

/-- The actual nonzero prime ideals with absolute norm at most `N`. -/
def primeIdealsUpTo (K : Type) [Field K] [NumberField K] (N : ℕ) : Finset (Ideal (𝓞 K)) := by
  classical
  exact (N.primesLE.biUnion (primeIdealsAbove K)).filter fun Q => Q.absNorm ≤ N

/-- The explicit finite family contains exactly the source prime ideals. -/
theorem mem_primeIdealsUpTo {K : Type} [Field K] [NumberField K] {Q : Ideal (𝓞 K)}
    {N : ℕ} : Q ∈ primeIdealsUpTo K N ↔ Q.IsPrime ∧ Q ≠ ⊥ ∧ Q.absNorm ≤ N := by
  classical
  constructor
  · intro h
    obtain ⟨hmem, hnorm⟩ := Finset.mem_filter.mp h
    obtain ⟨p, hp, hQ⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨hprime, hover⟩ := primeIdealsAbove_mem (Nat.prime_of_mem_primesLE hp) hQ
    let := hover
    refine ⟨hprime, ?_, hnorm⟩
    intro hzero
    have he := Q.over_def (Ideal.span {(p : ℤ)})
    have : Ideal.span {(p : ℤ)} = ⊥ := by simpa [hzero] using he
    rw [Ideal.span_singleton_eq_bot] at this
    exact (Nat.prime_of_mem_primesLE hp).ne_zero (by exact_mod_cast this)
  · rintro ⟨hprime, hzero, hnorm⟩
    let := hprime
    let : NeZero Q := ⟨hzero⟩
    let p := (Q.under ℤ).absNorm
    have hp : p.Prime := Nat.absNorm_under_prime Q
    let : Fact p.Prime := ⟨hp⟩
    have hnormpos : 0 < Q.absNorm := Nat.pos_of_ne_zero (fun h => hzero (Ideal.absNorm_eq_zero_iff.mp h))
    have hpN : p ≤ N := (Nat.le_of_dvd hnormpos
      (Int.absNorm_under_dvd_absNorm Q)).trans hnorm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_biUnion.mpr ⟨p, Nat.mem_primesLE.mpr ⟨hpN, hp⟩, ?_⟩, hnorm⟩
    apply (IsDedekindDomain.mem_primesOverFinset_iff _ _).mpr
      ⟨hprime, Int.liesOver_span_absNorm Q⟩
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero

/-- The rational-prime expansion equals a sum over all actual nonzero prime
ideals below the norm cutoff. -/
theorem numberFieldPsi_eq_primeIdealSum (K : Type) [Field K] [NumberField K]
    (N : ℕ) : numberFieldPsi K N =
      ∑ Q ∈ primeIdealsUpTo K N, primeIdealPowerWeight Q N := by
  classical
  unfold numberFieldPsi primeIdealsUpTo
  rw [← Finset.sum_biUnion (fun p hp q hq hne => primeIdealsAbove_disjoint K
    (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hq) hne)]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro Q hQ hnot
  have hnorm : N < Q.absNorm := by
    have : ¬ Q.absNorm ≤ N := fun h => hnot (Finset.mem_filter.mpr ⟨hQ, h⟩)
    omega
  unfold primeIdealPowerWeight
  rw [Nat.log_eq_zero_iff.mpr (Or.inl hnorm), Nat.cast_zero, zero_mul]

/-- The explicit sum defining psi is over the manuscript's nonzero prime ideals
and positive exponents, with the genuine ideal norm. -/
theorem numberFieldPsi_eq_explicitSum (K : Type) [Field K] [NumberField K]
    {N : ℕ} (hN : 0 < N) : numberFieldPsi K N =
      ∑ Q ∈ primeIdealsUpTo K N,
        ∑ j ∈ (Finset.Icc 1 N).filter (fun j => Q.absNorm ^ j ≤ N),
          Real.log (Q.absNorm : ℝ) := by
  rw [numberFieldPsi_eq_primeIdealSum]
  apply Finset.sum_congr rfl
  intro Q hQ
  obtain ⟨hprime, hzero, _⟩ := mem_primeIdealsUpTo.mp hQ
  have hnorm : 2 ≤ Q.absNorm := by
    have hn0 : Q.absNorm ≠ 0 := fun h => hzero (Ideal.absNorm_eq_zero_iff.mp h)
    have hn1 : Q.absNorm ≠ 1 := fun h => hprime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    omega
  exact primeIdealPowerWeight_eq_sum Q hN hnorm

/-- Passing from the full prime-power band to the degree-one band has uniform
square-root error, for the actual psi and degree-one prime sums. -/
theorem degreeOnePrimeSum_sub_psiBand_le (K : Type) [Field K] [NumberField K]
    {x : ℝ} (hx : 3 ≤ x) :
    |degreeOnePrimeSum K x - (numberFieldPsi K ⌊2*x⌋₊ - numberFieldPsi K ⌊x⌋₊)| ≤
      3 * (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log (2*x) := by
  have hx0 : 0 ≤ x := by linarith
  have hN₁ : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hN₂ : 0 < ⌊2*x⌋₊ := Nat.floor_pos.mpr (by linarith)
  obtain ⟨h₁, h₁'⟩ := numberFieldPsi_sub_theta K hN₁
  obtain ⟨h₂, h₂'⟩ := numberFieldPsi_sub_theta K hN₂
  have hn : 0 ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  have hl : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  have hs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hb (y : ℝ) (hy : 1 ≤ y) (hyx : y ≤ 2*x) (c : ℝ) (hc : 0 ≤ c)
      (hsy : Real.sqrt y ≤ c * Real.sqrt x) :
      (Module.finrank ℚ K : ℝ) * Real.sqrt ⌊y⌋₊ * Real.log (⌊y⌋₊ : ℝ) ≤
        c * (Module.finrank ℚ K : ℝ) * Real.sqrt x * Real.log (2*x) := by
    have hf : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    have hfpos : 0 < (⌊y⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hy
    have hlg := Real.log_le_log hfpos (hf.trans hyx)
    have hsf := (Real.sqrt_le_sqrt hf).trans hsy
    have hlog0 : 0 ≤ Real.log (⌊y⌋₊ : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.floor_pos.mpr hy)
    calc
      _ ≤ (Module.finrank ℚ K : ℝ) * (c * Real.sqrt x) * Real.log (2*x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsf hn) hlg hlog0
          (mul_nonneg hn (mul_nonneg hc hs))
      _ = _ := by ring
  have hsmall := hb x (by linarith) (by linarith) 1 (by norm_num) (by simp)
  have hbig := hb (2*x) (by linarith) le_rfl 2 (by norm_num) (by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hx0])
  rw [degreeOnePrimeSum_eq_theta_sub K hx0]
  apply abs_le.mpr
  constructor <;> nlinarith

end Hilbert326
