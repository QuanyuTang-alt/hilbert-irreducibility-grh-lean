module

public import StacksFrontier.RingTheory.Ideal.GoingUpGoingDown.Defs
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Going up or going down plus surjectivity forces a dimension inequality

Let `R → S` be a map of commutative rings with unit. A prime `q` of `S` *lies over* a
prime `p` of `R` when `q ∩ R = p`, i.e. `p` is the contraction of `q`, and the
induced map `Spec(S) → Spec(R)` sends `q ↦ q ∩ R`.

## Main results

If `R → S` satisfies either going up or going down, and the induced map `Spec(S) → Spec(R)`
is surjective, then `dim(R) ≤ dim(S)`.

The disjunction is inclusive — one of the two hypotheses suffices — so it is recorded as
two statements, `ringKrullDim_le_of_hasGoingUp` and `ringKrullDim_le_of_hasGoingDown`. Going
up and going down are Mathlib's `Algebra.HasGoingUp` and `Algebra.HasGoingDown` (Stacks 00HV).
Krull dimension is `ringKrullDim`, valued in the extended natural numbers `WithBot ℕ∞`, whose
ordering handles the degenerate zero-ring case `⊥` uniformly.

Surjectivity of `Spec(S) → Spec(R)` is expressed through
`PrimeSpectrum.comap (algebraMap R S) : PrimeSpectrum S → PrimeSpectrum R`: it says precisely
that every prime `p` of `R` has a prime `q` of `S` lying over `p`.

## Proof outline

Assume going up and take a chain of primes `p₀ ⊊ p₁ ⊊ ⋯ ⊊ p_e` in `R`. Surjectivity
gives a prime `q₀` of `S` lying over `p₀`, and going up extends this inductively to
`q₀ ⊊ q₁ ⊊ ⋯ ⊊ q_e` with `q_i` lying over `p_i` (Mathlib's
`Ideal.exists_ltSeries_of_hasGoingUp`). Hence `dim(S) ≥ e` for every chain length `e` realized
in `R`, giving `dim(S) ≥ dim(R)`. Going down is analogous, building the chain downward from a
prime lying over `p_e` (`Ideal.exists_ltSeries_of_hasGoingDown`).
-/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

open Order

/-- **Reduction helper.** To prove `krullDim α ≤ krullDim β` it suffices to show that
every chain (`LTSeries`) in `α` can be matched by a chain in `β` of at least the same
length. This is exactly the supremum-over-chains characterization of `krullDim`
(`Order.krullDim α = ⨆ p : LTSeries α, ↑p.length`): the left supremum is bounded by the
right one termwise. -/
theorem krullDim_le_of_chain_lift {α β : Type*} [Preorder α] [Preorder β]
    (H : ∀ l : LTSeries α, ∃ m : LTSeries β, l.length ≤ m.length) :
    krullDim α ≤ krullDim β := by
  rw [Order.krullDim, Order.krullDim]
  refine iSup_le fun l => ?_
  obtain ⟨m, hm⟩ := H l
  exact le_iSup_of_le m (by exact_mod_cast hm)

/-- **Chain-lifting lemma, going-up version.**
Under going up and surjectivity of `Spec(S) → Spec(R)`, every chain of primes in `R`
lifts to a chain in `S` of the same length: surjectivity supplies a prime of `S` over the
first prime of the chain, and Mathlib's `Ideal.exists_ltSeries_of_hasGoingUp` lifts the chain
from there. -/
theorem chain_lift_of_hasGoingUp [Algebra.HasGoingUp R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)))
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ m : LTSeries (PrimeSpectrum S), l.length ≤ m.length := by
  obtain ⟨q, hq⟩ := hsurj l.head
  have : q.asIdeal.LiesOver l.head.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
  obtain ⟨m, hm, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l q.asIdeal
  exact ⟨m, hm.ge⟩

/-- **Chain-lifting lemma, going-down version.**
Under going down and surjectivity of `Spec(S) → Spec(R)`, every chain of primes in `R`
lifts to a chain in `S` of the same length: surjectivity supplies a prime of `S` over the
last prime of the chain, and Mathlib's `Ideal.exists_ltSeries_of_hasGoingDown` lifts the chain
from there. -/
theorem chain_lift_of_hasGoingDown [Algebra.HasGoingDown R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)))
    (l : LTSeries (PrimeSpectrum R)) :
    ∃ m : LTSeries (PrimeSpectrum S), l.length ≤ m.length := by
  obtain ⟨q, hq⟩ := hsurj l.last
  have : q.asIdeal.LiesOver l.last.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
  obtain ⟨m, hm, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown l q.asIdeal
  exact ⟨m, hm.ge⟩

/-- **Going-up version.**
If `R → S` satisfies going up and the induced map `Spec(S) → Spec(R)` is
surjective, then `dim(R) ≤ dim(S)`.

This follows from `chain_lift_of_hasGoingUp` through `krullDim_le_of_chain_lift`, since
`ringKrullDim R` is `krullDim (PrimeSpectrum R)` by definition. -/
@[stacks 00OH, ega "IV 5.4.1" "(ii), special case"]
theorem ringKrullDim_le_of_hasGoingUp [Algebra.HasGoingUp R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S))) :
    ringKrullDim R ≤ ringKrullDim S :=
  krullDim_le_of_chain_lift (chain_lift_of_hasGoingUp hsurj)

/-- **Going-down version.**
If `R → S` satisfies going down and the induced map `Spec(S) → Spec(R)` is
surjective, then `dim(R) ≤ dim(S)`.

This follows from `chain_lift_of_hasGoingDown` through `krullDim_le_of_chain_lift`. -/
@[stacks 00OH, ega "IV 5.4.1" "(ii), special case"]
theorem ringKrullDim_le_of_hasGoingDown [Algebra.HasGoingDown R S]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S))) :
    ringKrullDim R ≤ ringKrullDim S :=
  krullDim_le_of_chain_lift (chain_lift_of_hasGoingDown hsurj)

-- ===== merged from Sec112/Tag00OI =====

/-!
# Homomorphisms and dimension: going up and maximal ideals

Let `R → S` be a ring map of commutative rings.

A prime ideal `q ⊆ S` *lies over* a prime ideal `p ⊆ R` if the contraction `q.under R` of `q`
equals `p`. For any prime ideal `q ⊆ S` its contraction is automatically a prime ideal of `R`.

The ring map satisfies *going up* (Mathlib's `Algebra.HasGoingUp`, Stacks 00HV) if, given prime
ideals `p ⊆ p'` in `R` and a prime ideal `q` in `S` lying over `p`, there exists a prime ideal
`q'` of `S` with `q ⊆ q'` which lies over `p'`.

## Main results

* `Ideal.isMaximal_under_of_hasGoingUp`: if `R → S` satisfies going up and `q ⊆ S` is a maximal
  ideal, then its contraction `q.under R` is a maximal ideal of `R`.
-/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **Stacks Tag 00OI.** If `R → S` satisfies going up and `q ⊆ S` is a maximal
ideal, then its contraction `q.under R` is a maximal ideal of `R`. -/
@[stacks 00OI]
theorem Ideal.isMaximal_under_of_hasGoingUp [Algebra.HasGoingUp R S]
    (q : Ideal S) [hq : q.IsMaximal] : (q.under R).IsMaximal := by
  -- get a maximal ideal `p'` containing the proper ideal `q.under R`, and apply going up
  obtain ⟨p', hp'max, hpp'⟩ := exists_le_maximal (q.under R) (IsPrime.under R q).ne_top
  obtain ⟨q', hqq', hq'prime, hq'lo⟩ := exists_ideal_ge_liesOver_of_le (p := q.under R) q hpp'
  -- q is maximal, q ⊆ q', q' prime hence proper, so q' = q and p' = q.under R
  rwa [hq'lo.over, ← hq.eq_of_le hq'prime.ne_top hqq'] at hp'max

-- ===== merged from Sec112/Tag00OJ =====

/-!
# Homomorphisms and dimension: integral ring maps

Let `R` and `S` be commutative rings and let `f : R → S` be a ring homomorphism such
that `S` is integral over `R`, that is, every `s ∈ S` is a root of a monic polynomial
with coefficients in `f(R)` (in Mathlib, `RingHom.IsIntegral f`). Then

1. `dim(R) ≥ dim(S)`, equivalently `ringKrullDim S ≤ ringKrullDim R`;
2. every closed point of `Spec(S)` maps to a closed point of `Spec(R)` under the
   induced map `Spec(f) = PrimeSpectrum.comap f`.

Here `dim(A)` is the Krull dimension `ringKrullDim A`, the supremum over chains of
prime ideals `𝔭₀ ⊊ ⋯ ⊊ 𝔭ₙ` of their length `n`, valued in `WithBot ℕ∞` and equal to
`-∞` only for the zero ring. The spectrum `Spec(A) = PrimeSpectrum A` is the set of
prime ideals of `A` with the Zariski topology, and a ring map `f : R → S` induces the
continuous map `PrimeSpectrum.comap f : Spec(S) → Spec(R)` sending `𝔮` to `f⁻¹(𝔮)`. A
point `x ∈ Spec(A)` is closed when `{x}` is closed, equivalently when `x.asIdeal` is a
maximal ideal of `A`.

The inequality is oriented so that `dim(R) ≥ dim(S)` reads as
`ringKrullDim S ≤ ringKrullDim R` for Mathlib's `≤` on `WithBot ℕ∞`; it holds because
contraction along `f` sends strict chains of primes in `S` to strict chains in `R`. No
injectivity, surjectivity or finiteness hypothesis on `f` is needed beyond
integrality.
-/

@[expose] public section

/-- **Stacks Tag 00OJ.** If `f : R → S` is a ring map making `S` integral over `R`,
then `ringKrullDim S ≤ ringKrullDim R` and every closed point of `Spec(S)` contracts
to a closed point of `Spec(R)`. -/
@[stacks 00OJ,
  ega "0 16.1.5" "dim(B) ≤ dim(A)",
  ega "IV 4.1.2" "(ii), special case",
  ega "IV 5.4.2" "Affine case",
  ega "IV 5.4.3" "dim(B) ≤ dim(A)",
  ega "IV 5.5.1" "special case",
  ega "IV 5.5.2" "special case",
  ega "IV 5.6.6" "special case"]
theorem integral_dim_up
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : f.IsIntegral) :
    ringKrullDim S ≤ ringKrullDim R ∧
    ∀ q : PrimeSpectrum S, IsClosed ({q} : Set (PrimeSpectrum S)) →
      IsClosed ({PrimeSpectrum.comap f q} : Set (PrimeSpectrum R)) := by
  let : Algebra R S := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  have halg : algebraMap R S = f := rfl
  constructor
  · -- (a) dimension inequality via strict monotonicity of the contraction map
    refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap f) ?_
    intro p q hpq
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hpq ⊢
    rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal, ← halg]
    have := p.isPrime
    exact Ideal.IsIntegral.under_lt_under hpq
  · -- (b) closed points map to closed points (maximal contracts to maximal)
    intro q hq
    rw [PrimeSpectrum.isClosed_singleton_iff_isMaximal] at hq ⊢
    rw [PrimeSpectrum.comap_asIdeal, ← halg]
    have := hq
    exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal q.asIdeal
