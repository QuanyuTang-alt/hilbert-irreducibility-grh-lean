module

public import Hilbert326.RuppertFunctionField
public import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! For an irreducible plane curve in characteristic zero, the space of
closed rational forms arising from the bounded numerator degrees consists
of the scalar multiples of its logarithmic differential. -/

public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial

variable {k : Type*} [Field k]

private theorem planeEquationMap_inj_below_degree (F U V : MvPolynomial (Fin 2) k)
    [Fact (Irreducible F)] (hU : U.totalDegree < F.totalDegree)
    (hV : V.totalDegree < F.totalDegree) (h : planeEquationMap F U = planeEquationMap F V) :
    U = V := by
  have hdiff : F ∣ U - V := (planeEquationMap_eq_zero_iff F _).mp (by
    rw [map_sub, h, sub_self])
  by_contra hn
  have H := totalDegree_le_of_dvd_of_isDomain hdiff (sub_ne_zero.mpr hn)
  exact (not_lt_of_ge H) ((totalDegree_sub U V).trans_lt (max_lt hU hV))

private theorem ruppert_gradient_case [CharZero k] [IsAlgClosed k]
    (i j : Fin 2) (hij : i ≠ j) (F G H : MvPolynomial (Fin 2) k)
    [Fact (Irreducible F)] (hj : pderiv j F ≠ 0)
    (hG : G.totalDegree < F.totalDegree) (hH : H.totalDegree < F.totalDegree)
    (he : ruppertEquation i j F G H = 0) :
    ∃ c : k, G = C c * pderiv i F ∧ H = C c * pderiv j F := by
  let L := planeEquationField F
  letI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let φ := planeEquationMap F
  let D := ruppertFieldDerivation i j F
  have hFi : (pderiv i F).totalDegree < F.totalDegree :=
    (ruppert_pderiv_totalDegree_le i F).trans_lt (by omega)
  have hFj : (pderiv j F).totalDegree < F.totalDegree :=
    (ruppert_pderiv_totalDegree_le j F).trans_lt (by omega)
  have hφF : φ F = 0 := (planeEquationMap_eq_zero_iff F F).mpr dvd_rfl
  have hb : φ (pderiv j F) ≠ 0 := fun hz => hFj.not_ge
    (totalDegree_le_of_dvd_of_isDomain ((planeEquationMap_eq_zero_iff F _).mp hz) hj)
  have hD : D ≠ 0 := by
    intro hz
    apply hb
    have hh := ruppertFieldDerivation_planeEquationMap i j F (X i)
    change D (φ (X i)) = φ (ruppertTangent i j F (X i)) at hh
    simpa [hz, ruppertTangent_apply, pderiv_X_self,
      pderiv_X_of_ne hij] using hh.symm
  have hcross : φ (pderiv j F)*φ G = φ (pderiv i F)*φ H := by
    have hz := congrArg φ he
    simp only [ruppertEquation, map_add, map_sub, map_mul, map_zero, hφF, zero_mul] at hz
    linear_combination -hz
  have hDd (P : MvPolynomial (Fin 2) k) :
      D (φ P) = φ (pderiv j F)*φ (pderiv i P) - φ (pderiv i F)*φ (pderiv j P) := by
    change ruppertFieldDerivation i j F (planeEquationMap F P) = _
    rw [ruppertFieldDerivation_planeEquationMap, ruppertTangent_apply]
    simp only [map_sub, map_mul, φ]
  have hDv : D (φ H) =
      φ (pderiv j (pderiv i F))*φ H - φ (pderiv j (pderiv j F))*φ G := by
    have hz := congrArg (fun P => φ (pderiv j P)) he
    simp only [ruppertEquation, map_add, map_sub, pderiv_mul, map_mul, map_zero,
      hφF, zero_mul] at hz
    rw [hDd]
    linear_combination -hz
  have hDb : D (φ (pderiv j F)) =
      φ (pderiv j F)*φ (pderiv j (pderiv i F)) - φ (pderiv i F)*φ (pderiv j (pderiv j F)) := by
    rw [hDd, pderiv_comm i j F]
  have hratio : D (φ H / φ (pderiv j F)) = 0 := by
    rw [D.leibniz_div, hDv, hDb]
    have hh : φ (pderiv j F) *
          (φ (pderiv j (pderiv i F))*φ H - φ (pderiv j (pderiv j F))*φ G) -
        φ H * (φ (pderiv j F)*φ (pderiv j (pderiv i F)) -
          φ (pderiv i F)*φ (pderiv j (pderiv j F))) = 0 := by
      linear_combination -φ (pderiv j (pderiv j F)) * hcross
    simp only [smul_eq_mul, hh, mul_zero]
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_derivation_eq_zero_of_trdeg_le_one
    D hD (trdeg_planeEquationField_le_one F) hratio
  have hφH : φ H = algebraMap k L c * φ (pderiv j F) := (div_eq_iff hb).mp hc.symm
  have hφG : φ G = algebraMap k L c * φ (pderiv i F) := by
    apply mul_left_cancel₀ hb
    rw [hcross, hφH]
    ring
  have hdC (s : Fin 2) (hs : (pderiv s F).totalDegree < F.totalDegree) :
      (C c * pderiv s F).totalDegree < F.totalDegree := by
    exact (totalDegree_mul _ _).trans_lt (by simpa only [totalDegree_C, zero_add] using hs)
  refine ⟨c, planeEquationMap_inj_below_degree F _ _ hG (hdC i hFi) ?_,
    planeEquationMap_inj_below_degree F _ _ hH (hdC j hFj) ?_⟩
  · change φ G = φ (C c * pderiv i F)
    rw [map_mul, show φ (C c) = algebraMap k L c from φ.commutes c]
    exact hφG
  · change φ H = φ (C c * pderiv j F)
    rw [map_mul, show φ (C c) = algebraMap k L c from φ.commutes c]
    exact hφH

/-- The irreducible characteristic-zero case of the Ruppert kernel theorem
for total-degree-bounded numerators. -/
theorem ruppert_irreducible_kernel [IsAlgClosed k] [CharZero k]
    (F G H : MvPolynomial (Fin 2) k) (hF : Irreducible F)
    (hG : G.totalDegree < F.totalDegree) (hH : H.totalDegree < F.totalDegree)
    (he : ruppertEquation (0 : Fin 2) 1 F G H = 0) :
    ∃ c : k, G = C c * pderiv 0 F ∧ H = C c * pderiv 1 F := by
  letI : Fact (Irreducible F) := ⟨hF⟩
  obtain ⟨j, hne, _⟩ := ruppert_exists_pderiv_of_top_degree F (by omega)
  fin_cases j
  · have hswap := ruppertEquation_swap (0 : Fin 2) 1 F G H
    rw [he, neg_zero] at hswap
    obtain ⟨c, hcH, hcG⟩ := ruppert_gradient_case 1 0 (by decide) F H G hne hH hG hswap
    exact ⟨c, hcG, hcH⟩
  · exact ruppert_gradient_case 0 1 (by decide) F G H hne hG hH he

end Hilbert326.Revised
