module

public import Hilbert326.RuppertKernel
public import Hilbert326.RuppertMatrix
public import Hilbert326.RuppertReducible
public import Hilbert326.MatrixMinor
import Mathlib.Tactic.FinCases

/-! The two rank conclusions of the total-degree Ruppert test. -/

public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Module
open scoped Pointwise

variable {k : Type*} [Field k] [CharZero k]

private def ruppertGradient (d : ℕ) (F : MvPolynomial (Fin 2) k) (hF : F.totalDegree ≤ d) :
    ruppertSpace k (d-1) × ruppertSpace k (d-1) :=
  (⟨pderiv 0 F, (mem_restrictTotalDegree _ _ _).mpr
    ((ruppert_pderiv_totalDegree_le 0 F).trans (Nat.sub_le_sub_right hF 1))⟩,
  ⟨pderiv 1 F, (mem_restrictTotalDegree _ _ _).mpr
    ((ruppert_pderiv_totalDegree_le 1 F).trans (Nat.sub_le_sub_right hF 1))⟩)

private theorem ruppertGradient_mem_ker (d : ℕ) (F : MvPolynomial (Fin 2) k)
    (hF : F.totalDegree ≤ d) :
    ruppertGradient d F hF ∈ LinearMap.ker (ruppertOperator d F hF) := by
  rw [LinearMap.mem_ker]
  apply Subtype.ext
  exact ruppertEquation_gradient 0 1 F

private theorem ruppertGradient_ne_zero (d : ℕ) (F : MvPolynomial (Fin 2) k)
    (hF : F.totalDegree ≤ d) (hpos : 0 < F.totalDegree) :
    ruppertGradient d F hF ≠ 0 := by
  intro hz
  obtain ⟨i, hi, _⟩ := ruppert_exists_pderiv_of_top_degree F hpos
  apply hi
  fin_cases i
  · exact congrArg (fun v : ruppertSpace k (d-1) × ruppertSpace k (d-1) => v.1.val) hz
  · exact congrArg (fun v : ruppertSpace k (d-1) × ruppertSpace k (d-1) => v.2.val) hz

private theorem ruppert_rank_add_nullity (d : ℕ) (F : MvPolynomial (Fin 2) k)
    (hF : F.totalDegree ≤ d) :
    (ruppertMatrix d F hF).rank + finrank k (LinearMap.ker (ruppertOperator d F hF)) =
      2 * Fintype.card (RuppertMonomial (d-1)) := by
  classical
  let B := (ruppertBasis k (d-1)).prod (ruppertBasis k (d-1))
  have h := (ruppertOperator d F hF).finrank_range_add_finrank_ker
  rw [Matrix.rank_eq_finrank_range_toLin _ (ruppertBasis k (d+(d-1))) B]
  change finrank k (LinearMap.range (Matrix.toLin B (ruppertBasis k (d+(d-1)))
    (LinearMap.toMatrix B (ruppertBasis k (d+(d-1))) (ruppertOperator d F hF)))) + _ = _
  rw [Matrix.toLin_toMatrix, h, Module.finrank_eq_card_basis B, Fintype.card_sum, two_mul]

/-- The rank in the irreducible case is exactly the number of columns
minus one. -/
theorem ruppertMatrix_rank_irreducible [IsAlgClosed k] (d : ℕ) (F : MvPolynomial (Fin 2) k)
    (hF : F.totalDegree = d) (hd : 0 < d) (hI : Irreducible F) :
    (ruppertMatrix d F hF.le).rank + 1 = 2 * Fintype.card (RuppertMonomial (d-1)) := by
  classical
  let T := ruppertOperator d F hF.le
  let g := ruppertGradient d F hF.le
  have hpos : 0 < F.totalDegree := hF.symm ▸ hd
  have hg := ruppertGradient_mem_ker d F hF.le
  have hker : LinearMap.ker T = Submodule.span k {g} := by
    apply le_antisymm
    · rintro ⟨u,v⟩ huv
      have hu := (mem_restrictTotalDegree _ _ _).mp u.property
      have hv := (mem_restrictTotalDegree _ _ _).mp v.property
      change ruppertOperator d F hF.le (u,v) = 0 at huv
      have he := congrArg Subtype.val huv
      change ruppertEquation (0 : Fin 2) 1 F u.val v.val = 0 at he
      obtain ⟨c, hc₁, hc₂⟩ := ruppert_irreducible_kernel F u v hI (by omega) (by omega) he
      apply Submodule.mem_span_singleton.mpr
      refine ⟨c, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · change c • pderiv (0 : Fin 2) F = u.val
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← hc₁]
      · change c • pderiv (1 : Fin 2) F = v.val
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← hc₂]
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hg)
  have hdim := finrank_span_singleton (K := k) (ruppertGradient_ne_zero d F hF.le hpos)
  have h := ruppert_rank_add_nullity d F hF.le
  change (ruppertMatrix d F hF.le).rank + finrank k (LinearMap.ker T) = _ at h
  rw [hker, hdim] at h
  exact h

set_option maxHeartbeats 2000000 in
/-- In the reducible case the kernel has dimension at least two. -/
theorem ruppertMatrix_rank_reducible (d : ℕ) (F : MvPolynomial (Fin 2) k)
    (hF : F.totalDegree = d) (hd : 0 < d) (hR : ¬ Irreducible F) :
    (ruppertMatrix d F hF.le).rank + 2 ≤ 2 * Fintype.card (RuppertMonomial (d-1)) := by
  classical
  let T := ruppertOperator d F hF.le
  let g := ruppertGradient d F hF.le
  have hpos : 0 < F.totalDegree := hF.symm ▸ hd
  obtain ⟨G, H, hG, hH, he, hspan⟩ := ruppert_reducible_extra_solution F hpos hR
  let w : ruppertSpace k (d-1) × ruppertSpace k (d-1) :=
    (⟨G, (mem_restrictTotalDegree _ _ _).mpr (by omega)⟩,
     ⟨H, (mem_restrictTotalDegree _ _ _).mpr (by omega)⟩)
  have hw : w ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker]
    exact Subtype.ext he
  have hgw : LinearIndependent k ![g,w] :=
      (LinearIndependent.pair_iff' (x := g) (y := w)
        (ruppertGradient_ne_zero d F hF.le hpos)).mpr fun c hc => by
    apply hspan
    refine ⟨c, ?_, ?_⟩
    · have hh := congrArg (fun v : ruppertSpace k (d-1) × ruppertSpace k (d-1) => v.1.val) hc
      change c • pderiv (0 : Fin 2) F = G at hh
      simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using hh.symm
    · have hh := congrArg (fun v : ruppertSpace k (d-1) × ruppertSpace k (d-1) => v.2.val) hc
      change c • pderiv (1 : Fin 2) F = H at hh
      simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq] using hh.symm
  let g' : LinearMap.ker T := ⟨g, ruppertGradient_mem_ker d F hF.le⟩
  let w' : LinearMap.ker T := ⟨w, hw⟩
  have hLI : LinearIndependent k ![g',w'] := by
    apply LinearIndependent.of_comp (LinearMap.ker T).subtype
    have hcomp : ((LinearMap.ker T).subtype ∘ ![g',w']) = ![g,w] := by
      funext i
      fin_cases i <;> rfl
    rwa [hcomp]
  have hdim : 2 ≤ finrank k (LinearMap.ker T) := by
    simpa only [Fintype.card_fin] using hLI.fintype_card_le_finrank
  have h := ruppert_rank_add_nullity d F hF.le
  change (ruppertMatrix d F hF.le).rank + finrank k (LinearMap.ker T) = _ at h
  omega

end Hilbert326.Revised
