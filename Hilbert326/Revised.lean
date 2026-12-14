module

public import Hilbert326.Statement

/-! Exact statement surface for `3.26_v1.tex`. The predicates below name the
three targets; defining them asserts neither their truth nor a proof. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326

/-- GRH for Dedekind zeta functions of number fields of degree at most d. -/
def BoundedGRH (d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ,
      0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- The dependence on T and P in Theorem 1.2 (`thm:main`). -/
def exceptionScale (P : Bivariate) (T : ℕ) : ℝ :=
  Real.sqrt T * (P.totalDegree : ℝ) ^ 2 *
    (complexity P + Real.log (2 * (T : ℝ))) * Real.log (2 * (T : ℝ))

/-- The scale in the prime specialization bound at complexity M. -/
def primeScale (d : ℕ) (M : ℝ) : ℝ :=
  (d : ℝ) ^ 4 * M ^ 2 * Real.log (2 * M) ^ 4

/-- Complexity after allowing an arithmetic progression of modulus m. -/
def progressionComplexity (P : Bivariate) (m : ℕ) : ℝ :=
  complexity P + (P.totalDegree : ℝ) * Real.log (2 * (m : ℝ))

/-- Target of `thm:main`: the constant is independent of P, d and T. -/
def ExceptionalStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ P : Bivariate, 0 < yDegree P →
    Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
    ∀ T : ℕ, 1 ≤ T → ((failures P T).card : ℝ) ≤ K * exceptionScale P T

/-- Target of `cor:prime`. -/
def PrimeStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Bivariate, 0 < yDegree P →
    Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
    ∃ t : ℕ, t.Prime ∧ (t : ℝ) ≤ C * primeScale P.totalDegree (complexity P) ∧
      Good P (t : ℤ)

/-- Target of `cor:progression`. It is the index u, not a + m*u, that is prime. -/
def ProgressionStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ P : Bivariate, 0 < yDegree P →
    Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
    ∀ m a : ℕ, 1 ≤ m → a < m →
    ∃ u : ℕ, u.Prime ∧
      (u : ℝ) ≤ C * primeScale P.totalDegree (progressionComplexity P m) ∧
      Good P ((a : ℤ) + (m : ℤ) * (u : ℤ))

end Hilbert326.Revised
