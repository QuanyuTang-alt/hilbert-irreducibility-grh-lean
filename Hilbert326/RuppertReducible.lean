module

public import Hilbert326.RuppertEquation
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! A reducible polynomial has a bounded closed form independent of its
logarithmic differential. A repeated factor supplies an exact form. -/

public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial

variable {k : Type*} [Field k] [CharZero k]

private theorem ruppert_degree_pos_of_not_unit (F : MvPolynomial (Fin 2) k)
    (hF : F ≠ 0) (hu : ¬ IsUnit F) : 0 < F.totalDegree := by
  by_contra! hd
  have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)
  have hc : F.coeff 0 ≠ 0 := fun h => hF (by rw [he, h, map_zero])
  exact hu ((isUnit_iff_eq_C_of_isReduced).mpr ⟨_, isUnit_iff_ne_zero.mpr hc, he⟩)

private theorem ruppert_repeated_factor (U B : MvPolynomial (Fin 2) k)
    (hU : 0 < U.totalDegree) (hB : B ≠ 0)
    (hU0 : U ≠ 0) :
    let F := U^2 * B
    ∃ G H : MvPolynomial (Fin 2) k,
      G.totalDegree < F.totalDegree ∧ H.totalDegree < F.totalDegree ∧
      ruppertEquation (0 : Fin 2) 1 F G H = 0 ∧
      ¬ ∃ c : k, G = C c * pderiv 0 F ∧ H = C c * pderiv 1 F := by
  intro F
  have hdF : F.totalDegree = 2*U.totalDegree + B.totalDegree := by
    change (U^2 * B).totalDegree = _
    rw [totalDegree_mul_of_isDomain (pow_ne_zero _ hU0) hB, pow_two,
      totalDegree_mul_of_isDomain hU0 hU0, two_mul]
  let V (i : Fin 2) := pderiv i U * B
  have hdV (i : Fin 2) : (V i).totalDegree ≤ U.totalDegree-1+B.totalDegree :=
    (totalDegree_mul _ _).trans (Nat.add_le_add_right (ruppert_pderiv_totalDegree_le i U) _)
  refine ⟨V 0, V 1, (hdV 0).trans_lt (by omega), (hdV 1).trans_lt (by omega), ?_, ?_⟩
  · change ruppertEquation (0 : Fin 2) 1 (U^2*B) (pderiv 0 U*B) (pderiv 1 U*B) = 0
    rw [ruppertEquation_mul, ruppertEquation_square_gradient, mul_zero]
  · rintro ⟨c, h₀, h₁⟩
    have hval (i : Fin 2) : V i = C c * pderiv i F := by
      fin_cases i
      · exact h₀
      · exact h₁
    by_cases hc : c = 0
    · obtain ⟨i, hi, _⟩ := ruppert_exists_pderiv_of_top_degree U hU
      have hn : V i ≠ 0 := mul_ne_zero hi hB
      exact hn (by simpa [hc] using hval i)
    · obtain ⟨i, hi, hd⟩ := ruppert_exists_pderiv_of_top_degree F (by omega)
      have he : (V i).totalDegree = (pderiv i F).totalDegree := by
        rw [hval, totalDegree_mul_of_isDomain (C_ne_zero.mpr hc) hi, totalDegree_C, zero_add]
      have hv := hdV i
      omega

private theorem ruppert_distinct_factor (U V : MvPolynomial (Fin 2) k)
    (hU : Irreducible U) (hV : V ≠ 0) (hVpos : 0 < V.totalDegree) (hdiv : ¬ U ∣ V) :
    let F := U * V
    ∃ G H : MvPolynomial (Fin 2) k,
      G.totalDegree < F.totalDegree ∧ H.totalDegree < F.totalDegree ∧
      ruppertEquation (0 : Fin 2) 1 F G H = 0 ∧
      ¬ ∃ c : k, G = C c * pderiv 0 F ∧ H = C c * pderiv 1 F := by
  intro F
  have hUpos := ruppert_degree_pos_of_not_unit U hU.ne_zero hU.not_isUnit
  have hdeg : F.totalDegree = U.totalDegree + V.totalDegree :=
    totalDegree_mul_of_isDomain hU.ne_zero hV
  let W (i : Fin 2) := pderiv i U * V
  have hdW (i : Fin 2) : (W i).totalDegree < F.totalDegree := by
    have hd := (totalDegree_mul (pderiv i U) V).trans
      (Nat.add_le_add_right (ruppert_pderiv_totalDegree_le i U) V.totalDegree)
    change (W i).totalDegree ≤ _ at hd
    omega
  refine ⟨W 0, W 1, hdW 0, hdW 1, ?_, ?_⟩
  · change ruppertEquation (0 : Fin 2) 1 (U*V) (pderiv 0 U*V) (pderiv 1 U*V) = 0
    rw [ruppertEquation_mul, ruppertEquation_gradient, mul_zero]
  · rintro ⟨c, h₀, h₁⟩
    have hval (i : Fin 2) : pderiv i U * V = C c * (pderiv i U*V + U*pderiv i V) := by
      rw [← pderiv_mul]
      change W i = C c * pderiv i F
      fin_cases i
      · exact h₀
      · exact h₁
    obtain ⟨i, hi, hd⟩ := ruppert_exists_pderiv_of_top_degree U hUpos
    have hprime := irreducible_iff_prime.mp hU
    have hnotU : ¬ U ∣ pderiv i U := fun h =>
      (Nat.not_le_of_lt (by omega)) (totalDegree_le_of_dvd_of_isDomain h hi)
    have hdivC : U ∣ C (1-c) := by
      have heq : C (1-c) * (pderiv i U*V) = U * (C c * pderiv i V) := by
        rw [map_sub, map_one]
        linear_combination hval i
      have hv' : U ∣ C (1-c) * (pderiv i U*V) := by rw [heq]; exact dvd_mul_right U _
      have hv := hprime.dvd_mul.mp hv'
      exact hv.resolve_right (fun hx => (hprime.dvd_mul.mp hx).elim hnotU hdiv)
    have hc : c = 1 := by
      by_contra hn
      have hunit : IsUnit (C (1-c) : MvPolynomial (Fin 2) k) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun he => hn he.symm))).map C
      exact hU.not_isUnit (isUnit_of_dvd_unit hdivC hunit)
    obtain ⟨j, hj, _⟩ := ruppert_exists_pderiv_of_top_degree V hVpos
    have hz : U * pderiv j V = 0 := by
      have h := hval j
      rw [hc, map_one, one_mul] at h
      linear_combination -h
    exact (mul_ne_zero hU.ne_zero hj) hz

/-- A reducible nonconstant polynomial in characteristic zero has a closed
form which is not proportional to its logarithmic differential. -/
theorem ruppert_reducible_extra_solution
    (F : MvPolynomial (Fin 2) k) (hF : 0 < F.totalDegree) (hred : ¬ Irreducible F) :
    ∃ G H : MvPolynomial (Fin 2) k,
      G.totalDegree < F.totalDegree ∧ H.totalDegree < F.totalDegree ∧
      ruppertEquation (0 : Fin 2) 1 F G H = 0 ∧
      ¬ ∃ c : k, G = C c * pderiv 0 F ∧ H = C c * pderiv 1 F := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  have hFnu : ¬ IsUnit F := fun h =>
    hF.ne' (isUnit_iff_totalDegree_of_isReduced.mp h).2
  obtain ⟨U, hU, V, rfl⟩ := WfDvdMonoid.exists_irreducible_factor hFnu hF0
  have hV0 : V ≠ 0 := fun h => hF0 (by rw [h, mul_zero])
  have hVnu : ¬ IsUnit V := fun h => hred (irreducible_mul_iff.mpr (.inl ⟨hU,h⟩))
  by_cases h : U ∣ V
  · obtain ⟨B, rfl⟩ := h
    have hB : B ≠ 0 := fun h => hV0 (by rw [h, mul_zero])
    simpa only [pow_two, mul_assoc] using ruppert_repeated_factor U B
      (ruppert_degree_pos_of_not_unit U hU.ne_zero hU.not_isUnit) hB hU.ne_zero
  · exact ruppert_distinct_factor U V hU hV0 (ruppert_degree_pos_of_not_unit V hV0 hVnu) h

end Hilbert326.Revised
