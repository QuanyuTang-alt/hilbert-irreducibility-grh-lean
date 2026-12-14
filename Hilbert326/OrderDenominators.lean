module

public import Hilbert326.LatticeIndex

/-! Clearing denominators uniformly, using only the finite integral basis
of the overorder. -/

public noncomputable section

namespace Hilbert326.Revised

open Module

/-- A common denominator for all elements of a ring with a finite integral
basis is obtained from finitely many individual denominators. -/
theorem uniform_order_denominator {A B : Type*} [CommRing A] [CommRing B]
    {ι : Type*} [Fintype ι] (b : Basis ι ℤ B) (i : A →+* B)
    (h : ∀ x : B, ∃ n : ℤ, n ≠ 0 ∧ ∃ a : A, i a = (n : B) * x) :
    ∃ z : ℤ, z ≠ 0 ∧ ∀ x : B, ∃ a : A, i a = (z : B) * x := by
  classical
  choose n hn a ha using fun j => h (b j)
  let z := ∏ j, n j
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hn j
  have hd (j : ι) : n j ∣ z := Finset.dvd_prod_of_mem n (Finset.mem_univ j)
  choose m hm using hd
  let c (j : ι) := m j • a j
  have hc (j : ι) : i (c j) = z • b j := by
    dsimp only [c]
    rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul, ha, ← mul_assoc, ← Int.cast_mul, mul_comm (m j), ← hm]
  refine ⟨z, hz, fun x => ⟨∑ j, (b.repr x j) • c j, ?_⟩⟩
  rw [← zsmul_eq_mul, map_sum]
  simp only [map_zsmul, hc]
  conv_rhs => rw [← b.sum_repr x, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [zsmul_eq_mul]
  ring

end Hilbert326.Revised
