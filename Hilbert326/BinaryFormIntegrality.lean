module

public import Hilbert326.Statement

/-! Integrality of the triangular basis elements for a nonmonic binary form. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial Finset

/-- The value of the high-degree tail, with each exponent lowered by `k-1`.
For `k = n-j+1` and `m = j`, this is the `j`th element of the triangular basis. -/
def binaryTail {K : Type*} [Field K] (f : ℤ[X]) (θ : K) (k m : ℕ) : K :=
  ∑ i ∈ range m, (f.coeff (k+i) : K) * θ ^ (i+1)

/-- An algebraic root of an integral polynomial need not itself be integral.
Its triangular binary-form elements nevertheless are integral, by evaluating
the high-degree or low-degree half according to the valuation subring. -/
theorem binaryTail_isIntegral {K : Type*} [Field K] (f : ℤ[X]) (θ : K)
    (hroot : f.eval₂ (Int.castRingHom K) θ = 0) (k m : ℕ)
    (hk : 0 < k) (hkm : f.natDegree < k+m) : IsIntegral ℤ (binaryTail f θ k m) := by
  rw [← mem_integralClosure_iff]
  change binaryTail f θ k m ∈ (integralClosure ℤ K).toSubring
  rw [Subring.eq_iInf_of_isIntegrallyClosedIn (R := (integralClosure ℤ K).toSubring), Subring.mem_iInf]
  intro V
  change binaryTail f θ k m ∈ V.1.toSubring
  rcases V.1.mem_or_inv_mem θ with hθ | hθ
  · unfold binaryTail
    exact sum_mem fun i _ => mul_mem (intCast_mem V.1.toSubring _) (pow_mem hθ _)
  · by_cases hz : θ = 0
    · simp [binaryTail, hz]
    have hr := eval₂_eq_sum_range' (Int.castRingHom K) hkm θ
    rw [hroot, Finset.sum_range_add] at hr
    let low : K := ∑ i ∈ range k, (f.coeff i : K) * (θ⁻¹) ^ (k-1-i)
    have hlow : low ∈ V.1.toSubring :=
      sum_mem fun i _ => mul_mem (intCast_mem V.1.toSubring _) (pow_mem hθ _)
    have hL : θ^(k-1) * low = ∑ i ∈ range k, (f.coeff i : K) * θ^i := by
      unfold low
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ k-1 := by have := Finset.mem_range.mp hi; omega
      rw [inv_pow, pow_sub₀ θ hz hi', mul_inv_rev, inv_inv]
      have hne : θ^(k-1) ≠ 0 := pow_ne_zero _ hz
      field_simp
    have hU : θ^(k-1) * binaryTail f θ k m =
        ∑ i ∈ range m, (f.coeff (k+i) : K) * θ^(k+i) := by
      unfold binaryTail
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, ← pow_add]
      congr 2
      omega
    have hzero : θ^(k-1) * (low + binaryTail f θ k m) = 0 := by
      rw [mul_add, hL, hU]
      exact hr.symm
    have htail : binaryTail f θ k m = -low := by
      have := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hz)
      exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using this)
    rw [htail]
    exact neg_mem hlow

end Hilbert326.Revised
