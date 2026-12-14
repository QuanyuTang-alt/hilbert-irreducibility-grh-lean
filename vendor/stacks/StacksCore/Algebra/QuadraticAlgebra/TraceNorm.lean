module

public import Mathlib.RingTheory.QuadraticAlgebra
public import StacksCore.RingTheory.Discriminant
public import StacksCore.RingTheory.NormTrace

/-! # Trace and Norm of Quadratic Algebra -/

@[expose] public section

open Algebra

namespace QuadraticAlgebra

variable {R : Type*} [CommRing R] {a b : R} (z : QuadraticAlgebra R a b)

-- `QuadraticAlgebra.trace` and its `trace_def`, `trace_one`, `trace_omega` lemmas used to live
-- here; Mathlib gained them in #42207 with identical statements, along with `trace_algebraMap`,
-- `trace_natCast`, `trace_intCast` and `trace_star`. Our `basis_zero` and `basis_one` went the
-- same way: Mathlib now has them as the `@[simp]` lemmas `basis_apply_zero` and `basis_apply_one`,
-- so `simpNF` reported ours as duplicates once the pin caught up. The matrix of left
-- multiplication and the norm bridge went too, at the v4.36.0 bump: Mathlib has them as
-- `Algebra.leftMulMatrix_quadraticAlgebra` and the `@[simp]` lemma
-- `Algebra.norm_quadraticAlgebra_apply`. What remains below are the bridges to our
-- `Algebra.trace'` and `discr'`, derived from Mathlib's `Algebra.trace_quadraticAlgebra_apply`
-- and `Algebra.discr_quadraticAlgebra`.

/-- Our `Algebra.trace'` agrees with the explicit formula in `QuadraticAlgebra.trace`. -/
@[simp] theorem trace_eq : Algebra.trace' R _ z = z.trace := by
  rw [← trace_eq_trace', trace_quadraticAlgebra_apply]

/-- The discriminant class of `QuadraticAlgebra R a b` is the class of `b ^ 2 + 4 * a`. -/
@[simp] theorem discr'_eq : discr' R (QuadraticAlgebra R a b) = .mk _ (b ^ 2 + 4 * a) := by
  rw [← mk_discr_eq_discr' (basis a b), discr_quadraticAlgebra, discr_def]

end QuadraticAlgebra
