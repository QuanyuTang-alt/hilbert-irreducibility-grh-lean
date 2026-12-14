module

public import Hilbert326.PrimeIdeals

/-! A sharp logarithmic budget for the finite set of primes dividing a
nonzero discriminant or auxiliary integer. -/

public noncomputable section

namespace Hilbert326.Revised

open Finset

/-- The logarithmic weight of any subset of the prime divisors of a nonzero
integer is at most the logarithm of its absolute value. -/
theorem badPrimeLogWeight (N : ℤ) (hN : N ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℤ) ∣ N) :
    (∑ p ∈ S, Real.log (p : ℝ)) ≤ Real.log (N.natAbs : ℝ) := by
  have hN' : 0 < N.natAbs := Nat.pos_of_ne_zero (by simpa using hN)
  have hsub : S ⊆ N.natAbs.primeFactors := by
    intro p hp
    obtain ⟨hprime, hdvd⟩ := hS p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, by simpa using Int.natAbs_dvd_natAbs.mpr hdvd, hN'.ne'⟩
  have hd : (∏ p ∈ S, p) ∣ N.natAbs :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  have hp (p : ℕ) (hp : p ∈ S) : 0 < (p : ℝ) := by exact_mod_cast (hS p hp).1.pos
  rw [← Real.log_prod (fun p hp' => (hp p hp').ne'), ← Nat.cast_prod]
  exact Real.log_le_log (by exact_mod_cast Finset.prod_pos (fun p h => (hS p h).1.pos))
    (by exact_mod_cast Nat.le_of_dvd hN' hd)

end Hilbert326.Revised
