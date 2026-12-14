module

public import Hilbert326.ResidueExtension
public import Hilbert326.FiberDiscriminant

/-! The determinant of an integer matrix kills the cokernel of its lattice map. -/

public noncomputable section

namespace Hilbert326.Revised

open Matrix Module

/-- For a square lattice map, its determinant times any vector is in its range. -/
theorem lattice_index_annihilates {ι A B : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (a : Basis ι ℤ A) (b : Basis ι ℤ B) (F : A →ₗ[ℤ] B) (x : B) :
    ∃ y : A, F y = (LinearMap.toMatrix a b F).det • x := by
  let M := LinearMap.toMatrix a b F
  let y := M.adjugate.toLin b a x
  have hM : M.toLin a b = F := Matrix.toLin_toMatrix a b F
  refine ⟨y, ?_⟩
  calc
    F y = (M * M.adjugate).toLin b b x := by
      rw [Matrix.toLin_mul_apply b a b, hM]
    _ = M.det • x := by
      apply b.repr.injective
      apply Finsupp.ext
      intro j
      simp [Matrix.mul_adjugate, Matrix.repr_toLin]

end Hilbert326.Revised
