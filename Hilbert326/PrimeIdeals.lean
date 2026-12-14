module

public import Hilbert326.Statement

/-! The left-hand side of the manuscript's equation (1), independent of any
unproved prime-ideal estimate. -/

@[expose] public noncomputable section

namespace Hilbert326

open NumberField
open scoped NumberField BigOperators

/-- The number of integral ideals of norm p. For prime p, these are exactly the
prime ideals of norm p (`prime_of_norm_eq_prime`). -/
def degreeOneCount (K : Type) [Field K] [NumberField K] (p : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // I.absNorm = p}

/-- The interval is open on the left and closed on the right, even for real X. -/
def degreeOnePrimeSum (K : Type) [Field K] [NumberField K] (X : ℝ) : ℝ :=
  ∑ p ∈ (⌊2 * X⌋₊.primesLE.filter fun (p : ℕ) => X < (p : ℝ)),
    (degreeOneCount K p : ℝ) * Real.log (p : ℝ)

/-- An integral ideal of rational prime norm is prime. -/
theorem prime_of_norm_eq_prime {K : Type} [Field K] [NumberField K]
    {p : ℕ} {I : Ideal (𝓞 K)} (hp : p.Prime) (hI : I.absNorm = p) : I.IsPrime := by
  apply Ideal.isPrime_of_irreducible_absNorm
  rw [hI]
  exact (Nat.irreducible_iff_nat_prime _).mpr hp

/-- An ideal of prime absolute norm lies above the rational prime with that norm. -/
theorem liesOver_of_norm_eq_prime {K : Type} [Field K] [NumberField K]
    {p : ℕ} {I : Ideal (𝓞 K)} (hp : p.Prime) (hI : I.absNorm = p) :
    I.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hIp : I.IsPrime := prime_of_norm_eq_prime hp hI
  have hI₀ : I ≠ ⊥ := by intro hz; rw [hz, Ideal.absNorm_bot] at hI; exact hp.ne_zero hI.symm
  letI : I.IsPrime := hIp
  letI : NeZero I := ⟨hI₀⟩
  have hq := Nat.absNorm_under_prime I
  have hdiv := Int.absNorm_under_dvd_absNorm I
  rw [hI] at hdiv
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv
  rw [← he]
  exact Int.liesOver_span_absNorm I

/-- The count of norm-p ideals is uniformly at most the field degree. -/
theorem degreeOneCount_le (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    degreeOneCount K p ≤ Module.finrank ℚ K := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hP : P ≠ ⊥ := by
    unfold P
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  let s := IsDedekindDomain.primesOverFinset P (𝓞 K)
  let f : {I : Ideal (𝓞 K) // I.absNorm = p} → s := fun I =>
    ⟨I.val, (IsDedekindDomain.mem_primesOverFinset_iff hP _).mpr
      ⟨prime_of_norm_eq_prime hp I.property, liesOver_of_norm_eq_prime hp I.property⟩⟩
  have hinj : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    exact congrArg (fun i : ↥s => (i : Ideal (𝓞 K))) e
  have hs : Nat.card s = s.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  unfold degreeOneCount
  exact (Nat.card_le_card_of_injective f hinj).trans (hs ▸
    Ideal.card_primesOverFinset_le_finrank (𝓞 K) ℚ K hP)

end Hilbert326
