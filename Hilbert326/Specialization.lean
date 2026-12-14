module

public import Hilbert326.Statement

/-! Specialization outside the zeros of the leading coefficient. -/

public noncomputable section

namespace Hilbert326

open Polynomial

theorem specialize_natDegree_le (P : Bivariate) (t : ℤ) :
    (specialize P t).natDegree ≤ yDegree P := by
  exact Polynomial.natDegree_map_le

/-- The specialized degree is preserved whenever the original leading coefficient
survives evaluation. -/
theorem specialize_natDegree_eq (P : Bivariate) (t : ℤ)
    (h : (asY P).leadingCoeff.eval₂ (Int.castRingHom ℚ) (t : ℚ) ≠ 0) :
    (specialize P t).natDegree = yDegree P := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (specialize_natDegree_le P t)
  rwa [specialize, yDegree, Polynomial.coeff_map, Polynomial.coeff_natDegree]

/-- The linear Y-case needs no arithmetic-geometric estimate. -/
theorem good_of_yDegree_one (P : Bivariate) (t : ℤ) (hP : yDegree P = 1)
    (h : (asY P).leadingCoeff.eval₂ (Int.castRingHom ℚ) (t : ℚ) ≠ 0) : Good P t := by
  have hd := specialize_natDegree_eq P t h
  have hnd : (specialize P t).natDegree = 1 := hd.trans hP
  have hn : specialize P t ≠ 0 := by intro hn; simp [hn] at hnd
  refine ⟨hd, Polynomial.irreducible_of_degree_eq_one ?_⟩
  rw [Polynomial.degree_eq_natDegree hn, hnd]; rfl

/-- For the parameters of the main theorem the integer height is positive. -/
theorem height_pos (P : Bivariate) (hP : P ≠ 0) : 0 < height P := by
  classical
  by_contra! h
  apply hP
  ext m
  by_contra hne
  have hmem : m ∈ P.support := MvPolynomial.mem_support_iff.2 (by simpa using hne)
  have hle : (P.coeff m).natAbs ≤ height P :=
    Finset.le_sup (f := fun m => (P.coeff m).natAbs) hmem
  have hz : (P.coeff m).natAbs = 0 := by omega
  exact (MvPolynomial.mem_support_iff.1 hmem) (Int.natAbs_eq_zero.mp hz)

end Hilbert326
