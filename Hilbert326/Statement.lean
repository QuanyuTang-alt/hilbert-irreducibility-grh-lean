module

public import Mathlib

/-! The statement surface for the quantitative specialization problem. In the bivariate
encoding, coordinate 0 is `Y` and coordinate 1 is `X`. -/

@[expose] public noncomputable section

namespace Hilbert326

open Polynomial

/-- Integral bivariate polynomials, with variable 0 = Y, variable 1 = X. -/
abbrev Bivariate := MvPolynomial (Fin 2) ℤ

/-- Regard the bivariate polynomial as a polynomial in Y with coefficients in ℤ[X]. -/
def asY (P : Bivariate) : Polynomial (Polynomial ℤ) :=
  (MvPolynomial.finSuccEquiv ℤ 1 P).map (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingHom

/-- Y-degree, before specialization. -/
def yDegree (P : Bivariate) : ℕ := (asY P).natDegree

/-- Maximum absolute value of the coefficients (zero for the zero polynomial). -/
def height (P : Bivariate) : ℕ :=
  P.support.sup fun m => (P.coeff m).natAbs

/-- Pass from ℤ[X][Y] to ℚ(X)[Y] by the standard coefficient inclusions. -/
def genericFiber (P : Bivariate) : Polynomial (RatFunc ℚ) :=
  (asY P).map ((algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ)))

/-- Substitute the integer t for X and retain Y, over ℚ. -/
def specialize (P : Bivariate) (t : ℤ) : Polynomial ℚ :=
  (asY P).map (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (t : ℚ))

/-- A successful specialization is irreducible and retains the original Y-degree. -/
def Good (P : Bivariate) (t : ℤ) : Prop :=
  (specialize P t).natDegree = yDegree P ∧ Irreducible (specialize P t)

/-- The failures among the positive integers at most T. -/
noncomputable def failures (P : Bivariate) (T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 T).filter fun t => ¬Good P (t : ℤ)

/-- The analytic-continuation premise in OpenAI's ERH statement, restricted to
number fields in universe zero. The value at 1 is irrelevant. -/
def IsDedekindZeta (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- Extended Riemann hypothesis for Dedekind zeta functions, in the form of
OpenAI's Comparator statement. This is an explicit premise, not a Lean axiom. -/
def ERH : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∀ Z : ℂ → ℂ,
    IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

/-- The quantity M in the manuscript. -/
def complexity (P : Bivariate) : ℝ :=
  2 + (P.totalDegree : ℝ) + Real.log (2 * (height P : ℝ))

/-- The logarithmic factor in the exception bound for the interval [1,T]. -/
def intervalComplexity (P : Bivariate) (T : ℕ) : ℝ :=
  2 + (P.totalDegree : ℝ) + Real.log (2 * (height P : ℝ) * (T : ℝ))

end Hilbert326
