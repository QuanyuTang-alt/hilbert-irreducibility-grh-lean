module

public import Hilbert326.FormNormReduction
public import Hilbert326.ActualCoefficientDiscriminant
public import Mathlib.NumberTheory.Chebyshev

/-! The actual finite set of primes excluded by the manuscript's geometric
norm and discriminant construction. Effective Noether-form production and
curve estimates are not premises of the final main results and are still
separate proof obligations. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Finset Hilbert326

/-- Small primes and the rational prime divisors of the actual bad integer. -/
def geometricBadPrimes (d : ℕ) (N : ℤ) : Finset ℕ :=
  Nat.primesLE (d^2) ∪ N.natAbs.primeFactors

/-- Outside the actual bad-prime set, the characteristic exceeds d² and
does not divide the actual bad integer. -/
theorem not_mem_geometricBadPrimes (d : ℕ) (N : ℤ) (hN : N ≠ 0)
    (p : ℕ) (hp : p.Prime) :
    p ∉ geometricBadPrimes d N ↔ d^2 < p ∧ ¬ (p : ℤ) ∣ N := by
  have hz : N.natAbs ≠ 0 := by simpa using hN
  simp only [geometricBadPrimes, Finset.mem_union, Nat.mem_primesLE, Nat.mem_primeFactors,
    hp, hz, and_true, true_and, not_or, not_le]
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  constructor
  · rintro ⟨hd, hn⟩
    exact ⟨hd, fun h => hn ⟨h, hz⟩⟩
  · rintro ⟨hd, hn⟩
    exact ⟨hd, fun h => hn h.1⟩

/-- The total logarithmic weight of the actual geometric bad-prime set
has no extra log(d) loss: Chebyshev bounds the small-prime part. -/
theorem geometricBadPrimes_logWeight_le (d : ℕ) (N : ℤ) (hN : N ≠ 0) :
    (∑ p ∈ geometricBadPrimes d N, Real.log (p : ℝ)) ≤
      Real.log 4 * (d : ℝ)^2 + Real.log |(N : ℝ)| := by
  have hs : (∑ p ∈ geometricBadPrimes d N, Real.log (p : ℝ)) ≤
      (∑ p ∈ Nat.primesLE (d^2), Real.log (p : ℝ)) +
        ∑ p ∈ N.natAbs.primeFactors, Real.log (p : ℝ) := by
    have he := Finset.sum_union_inter (s₁ := Nat.primesLE (d^2)) (s₂ := N.natAbs.primeFactors)
      (f := fun p : ℕ => Real.log (p : ℝ))
    change _ + _ = _ + _ at he
    have H : 0 ≤ ∑ p ∈ Nat.primesLE (d^2) ∩ N.natAbs.primeFactors, Real.log (p : ℝ) := by
      apply Finset.sum_nonneg
      intro p hp
      exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp (Finset.mem_inter.mp hp).1).2.one_le)
    change (∑ p ∈ Nat.primesLE (d^2) ∪ N.natAbs.primeFactors, Real.log (p : ℝ)) ≤ _
    linarith
  have hsmall : (∑ p ∈ Nat.primesLE (d^2), Real.log (p : ℝ)) ≤ Real.log 4 * (d : ℝ)^2 := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    convert Chebyshev.theta_le_log4_mul_x (x := (d^2 : ℕ)) (by positivity) using 1 <;> push_cast <;> rfl
  have hlarge : (∑ p ∈ N.natAbs.primeFactors, Real.log (p : ℝ)) ≤ Real.log |(N : ℝ)| := by
    have H := badPrimeLogWeight N hN N.natAbs.primeFactors (by
      intro p hp
      obtain ⟨hp', hd, _⟩ := Nat.mem_primeFactors.mp hp
      exact ⟨hp', by simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs).mp hd⟩)
    have he : (N.natAbs : ℝ) = |(N : ℝ)| := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    exact he ▸ H
  exact hs.trans (add_le_add hsmall hlarge)

/-- A product norm/discriminant integer keeps the original quadratic-degree
logarithmic budget. The witnesses here are genuine nonzero integers. -/
theorem geometric_product_log_budget (a D N : ℤ) (ha : a ≠ 0) (hD : D ≠ 0) (hN : N ≠ 0)
    (d : ℕ) (M C : ℝ) (hd : 1 ≤ d) (hM : 0 ≤ M)
    (hab : Real.log |(a : ℝ)| ≤ 6*M)
    (hDb : Real.log |(D : ℝ)| ≤ 24*(d : ℝ)^2*M)
    (hNb : Real.log |(N : ℝ)| ≤ C*(d : ℝ)^2*M) :
    a*D*N ≠ 0 ∧ Real.log |((a*D*N : ℤ) : ℝ)| ≤ (30+C)*(d : ℝ)^2*M := by
  refine ⟨mul_ne_zero (mul_ne_zero ha hD) hN, ?_⟩
  have har : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  push_cast
  rw [abs_mul, abs_mul, Real.log_mul (mul_ne_zero (abs_ne_zero.mpr har) (abs_ne_zero.mpr hDr))
    (abs_ne_zero.mpr hNr), Real.log_mul (abs_ne_zero.mpr har) (abs_ne_zero.mpr hDr)]
  have hds : (1 : ℝ) ≤ (d : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hd)
  have he : 6*M ≤ 6*(d : ℝ)^2*M := by nlinarith
  nlinarith

end Hilbert326.Revised
