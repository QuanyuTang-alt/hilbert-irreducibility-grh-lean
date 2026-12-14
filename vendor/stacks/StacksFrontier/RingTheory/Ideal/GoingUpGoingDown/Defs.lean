module
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

/-!
# Going up and going down for ring maps

Let `R → S` be a ring map. Stacks tag 00HV defines:

* *going up*: given primes `p ⊆ p'` in `R` and a prime `q` of `S` lying over `p`, there is a prime
  `q'` of `S` with `q ⊆ q'` lying over `p'`;
* *going down*: given primes `p ⊆ p'` in `R` and a prime `q'` of `S` lying over `p'`, there is a
  prime `q` of `S` with `q ⊆ q'` lying over `p`.

Here a prime `q` of `S` "lies over" a prime `p` of `R` when its contraction is `p`, i.e.
`Ideal.comap (algebraMap R S) q = p`.

These are Mathlib's classes `Algebra.HasGoingUp` and `Algebra.HasGoingDown`, whose fields ask for
the lift only along a strict inclusion `p < p'` and phrase lying over with `Ideal.LiesOver`. This
file records the source's literal conditions as characterisations of those classes.

## Main results

* `Algebra.hasGoingUp_iff_exists_ge_comap_eq`: Stacks 00HV (1).
* `Algebra.hasGoingDown_iff_exists_le_comap_eq`: Stacks 00HV (2).
-/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

namespace Algebra

/-- **Stacks 00HV (1)**, as stated in the source: `R → S` satisfies *going up* if for all primes
`p ⊆ p'` of `R` and every prime `q` of `S` lying over `p` (that is,
`Ideal.comap (algebraMap R S) q = p`), there exists a prime `q'` of `S` with `q ⊆ q'` lying over
`p'`. This is Mathlib's `Algebra.HasGoingUp R S`. -/
@[stacks 00HV "(1): the source's going up, as an iff for Mathlib's `Algebra.HasGoingUp`"]
theorem hasGoingUp_iff_exists_ge_comap_eq :
    HasGoingUp R S ↔ ∀ (p p' : Ideal R), p.IsPrime → p'.IsPrime → p ≤ p' →
      ∀ (q : Ideal S), q.IsPrime → q.comap (algebraMap R S) = p →
        ∃ q' : Ideal S, q'.IsPrime ∧ q ≤ q' ∧ q'.comap (algebraMap R S) = p' := by
  refine ⟨fun _ p p' _ _ hpp' q _ hq ↦ ?_, fun h ↦ ⟨fun {p'} _ q _ hlt ↦ ?_⟩⟩
  · have : q.LiesOver p := ⟨hq.symm⟩
    obtain ⟨q', hqq', hq', hq'p'⟩ := Ideal.exists_ideal_ge_liesOver_of_le (p := p) (q := p') q hpp'
    exact ⟨q', hq', hqq', hq'p'.over.symm⟩
  · obtain ⟨q', hq', hqq', hq'p'⟩ :=
      h (q.under R) p' inferInstance inferInstance hlt.le q inferInstance rfl
    exact ⟨q', hqq', hq', ⟨hq'p'.symm⟩⟩

/-- **Stacks 00HV (2)**, as stated in the source: `R → S` satisfies *going down* if for all primes
`p ⊆ p'` of `R` and every prime `q'` of `S` lying over `p'` (that is,
`Ideal.comap (algebraMap R S) q' = p'`), there exists a prime `q` of `S` with `q ⊆ q'` lying over
`p`. This is Mathlib's `Algebra.HasGoingDown R S`. -/
@[stacks 00HV "(2): the source's going down, as an iff for Mathlib's `Algebra.HasGoingDown`"]
theorem hasGoingDown_iff_exists_le_comap_eq :
    HasGoingDown R S ↔ ∀ (p p' : Ideal R), p.IsPrime → p'.IsPrime → p ≤ p' →
      ∀ (q' : Ideal S), q'.IsPrime → q'.comap (algebraMap R S) = p' →
        ∃ q : Ideal S, q.IsPrime ∧ q ≤ q' ∧ q.comap (algebraMap R S) = p := by
  refine ⟨fun _ p p' _ _ hpp' q' _ hq' ↦ ?_, fun h ↦ ⟨fun {p} _ q' _ hlt ↦ ?_⟩⟩
  · have : q'.LiesOver p' := ⟨hq'.symm⟩
    obtain ⟨q, hqq', hq, hqp⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := p') q' hpp'
    exact ⟨q, hq, hqq', hqp.over.symm⟩
  · obtain ⟨q, hq, hqq', hqp⟩ :=
      h p (q'.under R) inferInstance inferInstance hlt.le q' inferInstance rfl
    exact ⟨q, hqq', hq, ⟨hqp.symm⟩⟩

end Algebra
