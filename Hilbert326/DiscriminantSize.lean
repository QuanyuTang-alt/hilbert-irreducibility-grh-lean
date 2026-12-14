module

public import Hilbert326.BadPrimeWeight

/-! Size of the discriminant integer that excludes bad primes. The Leibniz
bound for the Sylvester determinant suffices for the same logarithmic order
as Hadamard's inequality. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial

/-- If the absolute values of the coefficients are at most `H`, the Sylvester
matrix of `f` and its derivative is bounded entrywise by `n * H`. -/
theorem abs_resultant_derivative_le (f : ℤ[X]) (H : ℤ) (hH : 0 ≤ H)
    (hf : 0 < f.natDegree) (hc : ∀ j, |f.coeff j| ≤ H) :
    |f.resultant f.derivative| ≤
      ((f.natDegree + f.derivative.natDegree).factorial : ℤ) *
        ((f.natDegree : ℤ) * H) ^ (f.natDegree + f.derivative.natDegree) := by
  have hcoef (j : ℕ) : |f.coeff j| ≤ (f.natDegree : ℤ) * H := by
    have hn : (1 : ℤ) ≤ f.natDegree := by exact_mod_cast hf
    exact (hc j).trans (by simpa using mul_le_mul_of_nonneg_right hn hH)
  have hdcoef (j : ℕ) : |f.derivative.coeff j| ≤ (f.natDegree : ℤ) * H := by
    rw [coeff_derivative]
    by_cases hj : j+1 ≤ f.natDegree
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (j : ℤ) + 1), mul_comm (f.natDegree : ℤ) H]
      exact mul_le_mul (hc (j+1)) (by exact_mod_cast hj) (by positivity) hH
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j+1), zero_mul, abs_zero]
      positivity
  have h := Matrix.det_le (A := f.sylvester f.derivative f.natDegree f.derivative.natDegree)
    (abv := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)) (x := (f.natDegree : ℤ) * H) (fun i j => by
      change |(f.sylvester f.derivative f.natDegree f.derivative.natDegree) i j| ≤ _
      induction j using Fin.addCases <;>
        simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
        split_ifs <;> first | apply hcoef | apply hdcoef | (rw [abs_zero]; positivity))
  simpa only [resultant, AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] using h

/-- Effective bound for the logarithm of `|b discr(f)|`, when this product is
nonzero, with `b` the leading coefficient. -/
theorem log_leadingCoeff_mul_discr_le (f : ℤ[X]) (H : ℤ) (hH : 1 ≤ H)
    (hf : 0 < f.natDegree) (hc : ∀ j, |f.coeff j| ≤ H)
    (hz : f.leadingCoeff * f.discr ≠ 0) :
    Real.log |((f.leadingCoeff * f.discr : ℤ) : ℝ)| ≤
      4 * (f.natDegree : ℝ) * Real.log (2 * (f.natDegree : ℝ) * (H : ℝ)) := by
  let n := f.natDegree
  let N := f.natDegree + f.derivative.natDegree
  have hN : N ≤ 2*n := by
    have h := natDegree_derivative_le f
    dsimp [N, n]
    omega
  have hv : |f.resultant f.derivative| = |f.leadingCoeff * f.discr| := by
    conv_lhs => rw [natDegree_derivative, resultant_deriv (natDegree_pos_iff_degree_pos.mp hf)]
    rw [mul_assoc, abs_mul, abs_pow]
    simp
  have hB : (1:ℤ) ≤ (n:ℤ)*H := by
    have hn' : (1:ℤ) ≤ n := by exact_mod_cast hf
    nlinarith
  have hS : |f.leadingCoeff * f.discr| ≤ (N:ℤ)^N * ((n:ℤ)*H)^N := by
    rw [← hv]
    exact (abs_resultant_derivative_le f H (by omega) hf hc).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow N) (by positivity))
  have hNR : (N:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hN
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hf
  have hHR : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hR : |((f.leadingCoeff * f.discr : ℤ) : ℝ)| ≤ (N:ℝ)^N * ((n:ℝ)*H)^N := by exact_mod_cast hS
  have hZ : 0 < |((f.leadingCoeff * f.discr : ℤ) : ℝ)| := by exact abs_pos.mpr (by exact_mod_cast hz)
  let u : ℝ := 2 * n * (H:ℝ)
  have hu : 1 ≤ u := by dsimp [u]; nlinarith
  have h₁ : (N:ℝ) ≤ u := hNR.trans (by dsimp [u]; nlinarith)
  have h₂ : (n:ℝ)*H ≤ u := by dsimp [u]; nlinarith
  have hpow : (N:ℝ)^N * ((n:ℝ)*H)^N ≤ u^(2*N) := by
    rw [show 2*N = N+N by omega, pow_add u N N]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _) (pow_le_pow_left₀ (by positivity) h₂ _)
      (by positivity) (by positivity)
  refine (Real.log_le_log hZ (hR.trans hpow)).trans ?_
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_two]
  change (2*(N:ℝ)) * Real.log u ≤ 4 * (n:ℝ) * Real.log u
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hu)

end Hilbert326.Revised
