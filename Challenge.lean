module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.CStarAlgebra.Classes

/-! # Uniform polynomial bounds for Hilbert irreducibility under GRH

This challenge states Theorem `thm:main` and Corollary `cor:prime` of the manuscript
by Quanyu Tang, Lei Wu, and Shenhao Xu. The first bounds the exceptional integers up
to `T`. The second gives a prime at which irreducibility and the degree in `Y` are
preserved. The constants are quantified before the input polynomial and `T` so the
bounds are uniform.
-/

@[expose]public noncomputable section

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

-- Explicit numeral witnesses keep this standalone statement aligned with the proof.
theorem ERH._proof_1 : Nat.AtLeastTwo ((1 : ℕ) + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (1 : ℕ) (@Nat.instNeZeroSucc (0 : ℕ))

local notation "realTwo" =>
  @OfNat.ofNat ℝ (nat_lit 2)
    (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast ERH._proof_1)

/-- The manuscript's complexity `M = 2 + d + log(2H)`. -/
def complexity (P : Bivariate) : ℝ :=
  realTwo + (P.totalDegree : ℝ) + Real.log (realTwo * (height P : ℝ))

end Hilbert326

namespace Hilbert326.Revised

open Hilbert326

theorem BoundedGRH._proof_1 : Nat.AtLeastTwo ((1 : ℕ) + 1) :=
  @Nat.instAtLeastTwoHAddOfNat (1 : ℕ) (@Nat.instNeZeroSucc (0 : ℕ))

local notation "realTwo" =>
  @OfNat.ofNat ℝ (nat_lit 2)
    (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast BoundedGRH._proof_1)

/-- GRH for Dedekind zeta functions of number fields of degree at most d. -/
def BoundedGRH (d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K ≤ d →
    ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ,
      0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / realTwo

/-- The dependence on T and P in Theorem 1.2 (`thm:main`). -/
def exceptionScale (P : Bivariate) (T : ℕ) : ℝ :=
  Real.sqrt T * (P.totalDegree : ℝ) ^ 2 *
    (complexity P + Real.log (realTwo * (T : ℝ))) * Real.log (realTwo * (T : ℝ))

/-- The scale in the prime specialization bound at complexity M. -/
def primeScale (d : ℕ) (M : ℝ) : ℝ :=
  (d : ℝ) ^ 4 * M ^ 2 * Real.log (realTwo * M) ^ 4

/-- Theorem `thm:main`: under degree-bounded GRH, the exception estimate holds
for every positive integer `T` with an absolute constant. -/
theorem exceptional_specializations :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Bivariate, 0 < yDegree P →
      Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
      ∀ T : ℕ, 1 ≤ T → ((failures P T).card : ℝ) ≤ C * exceptionScale P T := by
  sorry

/-- Corollary `cor:prime`: under the same GRH hypothesis there is a positive prime
with irreducible, degree-preserving specialization at the claimed scale. -/
theorem prime_specialization :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Bivariate, 0 < yDegree P →
      Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
      ∃ t : ℕ, t.Prime ∧ (t : ℝ) ≤ C * primeScale P.totalDegree (complexity P) ∧
        Good P (t : ℤ) := by
  sorry

end Hilbert326.Revised
