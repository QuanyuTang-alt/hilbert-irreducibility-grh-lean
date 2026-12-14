module

public import Hilbert326.MainAssembly
public import Hilbert326.RevisedPrime
public import Hilbert326.StacksAffineWeil
public import Hilbert326.DedekindPsiTent

public section

namespace Hilbert326.Revised

open Hilbert326

/-- Theorem `thm:main`: under degree-bounded GRH, the exception estimate holds
for every positive integer `T` with an absolute constant. -/
theorem exceptional_specializations :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Bivariate, 0 < yDegree P →
      Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
      ∀ T : ℕ, 1 ≤ T → ((failures P T).card : ℝ) ≤ C * exceptionScale P T := by
  obtain ⟨A, hA, hψ⟩ := Hilbert326TauCeti.exists_uniform_numberFieldPsi_tent_bound_of_GRH
  exact exceptional_of_psi_tent_and_affine_weil hA.le affinePlaneWeilUpper_proved hψ

/-- Corollary `cor:prime`: under the same GRH hypothesis there is a positive prime
with irreducible, degree-preserving specialization at the claimed scale. -/
theorem prime_specialization :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Bivariate, 0 < yDegree P →
      Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
      ∃ t : ℕ, t.Prime ∧ (t : ℝ) ≤ C * primeScale P.totalDegree (complexity P) ∧
        Good P (t : ℤ) := by
  exact prime_of_exceptional exceptional_specializations

end Hilbert326.Revised
