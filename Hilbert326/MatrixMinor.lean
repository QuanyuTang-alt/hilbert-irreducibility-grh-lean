module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Selecting nonzero minors by selecting bases from the sets of columns
and rows. -/

public noncomputable section

namespace Hilbert326.Revised

open Module Submodule

/-- A matrix of rank at least r over a field has a nonzero r-by-r minor. -/
theorem exists_matrix_minor_det_ne_zero {m n k : Type*} [Field k] [Fintype m] [Fintype n]
    (A : Matrix m n k) (r : ℕ) (hr : r ≤ A.rank) :
    ∃ row : Fin r → m, ∃ col : Fin r → n, (A.submatrix row col).det ≠ 0 := by
  classical
  obtain ⟨cols, hcols, _, hindep⟩ := exists_fun_fin_finrank_span_eq k (Set.range A.col)
  have hn : r ≤ finrank k (span k (Set.range A.col)) := by
    simpa only [Matrix.finrank_span_range_col] using hr
  let ec : Fin r → Fin (finrank k (span k (Set.range A.col))) := Fin.castLE hn
  choose col hcol using fun i : Fin r => hcols (ec i)
  let B := A.submatrix id col
  have hB : LinearIndependent k B.col := by
    convert hindep.comp ec (Fin.castLE_injective hn) using 1
    ext i
    exact congrFun (hcol _) _
  have hinj := Matrix.mulVec_injective_iff.mpr hB
  have hm : finrank k (span k (Set.range B.row)) = r := by
    rw [Matrix.finrank_span_range_row, ← Matrix.finrank_range_mulVecLin,
      LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]
  obtain ⟨rows, hrows, _, hrindep⟩ := exists_fun_fin_finrank_span_eq k (Set.range B.row)
  let er : Fin r → Fin (finrank k (span k (Set.range B.row))) := Fin.castLE hm.ge
  choose row hrow using fun i : Fin r => hrows (er i)
  have hsub : LinearIndependent k (A.submatrix row col).row := by
    convert hrindep.comp er (Fin.castLE_injective hm.ge) using 1
    ext i
    exact congrFun (hrow _) _
  exact ⟨row, col, isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hsub))⟩

/-- A minor larger than the rank has determinant zero. -/
theorem matrix_minor_det_zero_of_rank_lt {m n k : Type*} [Field k] [Fintype m] [Fintype n]
    (A : Matrix m n k) (r : ℕ) (hr : A.rank < r) (row : Fin r → m) (col : Fin r → n) :
    (A.submatrix row col).det = 0 := by
  by_contra hn
  have h := Matrix.rank_of_det_ne_zero hn
  rw [Fintype.card_fin] at h
  exact hr.not_ge (h ▸ Matrix.rank_submatrix_le A row col)

end Hilbert326.Revised
