module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring

/-! The polynomial equation for a closed rational differential form on
the complement of a plane curve, and its behavior under multiplication. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial

variable {σ k : Type*} [CommRing k]

/-- The numerator after clearing the squared denominator in the
closedness equation for the rational form. -/
def ruppertEquation (i j : σ) (F G H : MvPolynomial σ k) : MvPolynomial σ k :=
  F * (pderiv j G - pderiv i H) - pderiv j F * G + pderiv i F * H

theorem ruppertEquation_swap (i j : σ) (F G H : MvPolynomial σ k) :
    ruppertEquation j i F H G = -ruppertEquation i j F G H := by
  unfold ruppertEquation
  ring

/-- Multiplying a denominator and both numerators by the same polynomial
multiplies the cleared equation by the square of that polynomial. -/
theorem ruppertEquation_mul (i j : σ) (F G H B : MvPolynomial σ k) :
    ruppertEquation i j (F*B) (G*B) (H*B) = B^2 * ruppertEquation i j F G H := by
  simp only [ruppertEquation, pderiv_mul]
  ring

/-- The logarithmic differential of a polynomial satisfies the equation. -/
theorem ruppertEquation_gradient (i j : σ) (F : MvPolynomial σ k) :
    ruppertEquation i j F (pderiv i F) (pderiv j F) = 0 := by
  unfold ruppertEquation
  rw [pderiv_comm j i F]
  ring

/-- The gradient also solves the equation when the denominator is the
square of the polynomial, corresponding to the differential of its inverse. -/
theorem ruppertEquation_square_gradient (i j : σ) (F : MvPolynomial σ k) :
    ruppertEquation i j (F^2) (pderiv i F) (pderiv j F) = 0 := by
  unfold ruppertEquation
  rw [pderiv_comm j i F]
  simp only [pow_two, pderiv_mul]
  ring

private theorem weight_add_single (m : σ →₀ ℕ) (i : σ) :
    (m + Finsupp.single i 1).sum (fun _ n => n) = m.sum (fun _ n => n) + 1 := by
  classical
  rw [Finsupp.sum_add_index' (h := fun (_ : σ) (n : ℕ) => n)
    (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index]
  rfl

/-- A partial derivative drops the total degree by at least one. -/
theorem ruppert_pderiv_totalDegree_le (i : σ) (F : MvPolynomial σ k) :
    (pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hne : F.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro hz
    apply mem_support_iff.mp hm
    rw [coeff_pderiv, hz, zero_mul]
  have hd := le_totalDegree (mem_support_iff.mpr hne)
  rw [weight_add_single] at hd
  omega

/-- In characteristic zero a nonconstant polynomial has a partial
derivative of degree exactly one less than the polynomial. -/
theorem ruppert_exists_pderiv_of_top_degree [IsDomain k] [CharZero k]
    (F : MvPolynomial σ k) (hF : 0 < F.totalDegree) :
    ∃ i : σ, pderiv i F ≠ 0 ∧ (pderiv i F).totalDegree + 1 = F.totalDegree := by
  classical
  have hnF : F ≠ 0 := by rintro rfl; simp at hF
  obtain ⟨m, hm, hdegree⟩ := Finset.exists_mem_eq_sup F.support
    (support_nonempty.mpr hnF) (fun m => m.sum (fun _ n => n))
  have hwt : m.sum (fun _ n => n) = F.totalDegree := hdegree.symm
  have hmon : m ≠ 0 := by
    intro hz
    rw [hz, Finsupp.sum_zero_index] at hwt
    omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hmon
  have hipos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let n := m - Finsupp.single i 1
  have hn : n + Finsupp.single i 1 = m := by
    ext j
    by_cases hji : j = i
    · subst j
      simpa [n, Finsupp.sub_apply] using (show m i - 1 + 1 = m i by omega)
    · simp [n, Finsupp.single_eq_of_ne hji]
  have hni : n i + 1 = m i := by simpa using DFunLike.congr_fun hn i
  have hcoeff : (pderiv i F).coeff n ≠ 0 := by
    rw [coeff_pderiv, hn, ← Nat.cast_one, ← Nat.cast_add, hni]
    exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_ne_zero.mpr hipos.ne')
  have hle := le_totalDegree (mem_support_iff.mpr hcoeff)
  rw [← hn, weight_add_single] at hwt
  have hu := ruppert_pderiv_totalDegree_le i F
  exact ⟨i, fun hz => hcoeff (by simp [hz]), by omega⟩

end Hilbert326.Revised
