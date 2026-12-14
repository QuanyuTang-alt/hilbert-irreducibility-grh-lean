module

public import Hilbert326.FiberResidue
public import Hilbert326.FiberEvaluation

/-! Comparison for the actual arithmetic root average. Bad primes cost only the
sum of their logarithms times the degree, without bounding root counts there. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial Module Finset

/-- The degree of one component, with the canonical number-field instances. -/
def fiberFieldDegree (f : ℤ[X]) (hf : f ≠ 0) (I : MaximalSpectrum (fiberAlgebra f)) : ℕ := by
  letI := fiberFieldField f I
  letI := fiberField_numberField f hf I
  let D : Algebra ℚ (fiberField f I) := DivisionRing.toRatAlgebra
  exact @Module.finrank ℚ (fiberField f I) _ _ D.toModule

theorem fiberFieldDegree_sum (f : ℤ[X]) (hf : f ≠ 0)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) :
    ∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberFieldDegree f hf I = f.natDegree := by
  rw [← fiberField_sum_finrank f hf hs.squarefree]
  congr 1
  funext I
  unfold fiberFieldDegree
  letI := fiberFieldField f I
  letI := fiberField_numberField f hf I
  let A : Algebra ℚ (fiberField f I) := Ideal.instAlgebraQuotient ℚ I.asIdeal
  have hA : A = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact congrArg (fun a : Algebra ℚ (fiberField f I) =>
    @Module.finrank ℚ (fiberField f I) _ _ a.toModule) hA.symm

theorem fiberDegreeOneCount_sum_le (f : ℤ[X]) (hf : f ≠ 0)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) (p : ℕ) (hp : p.Prime) :
    (∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberDegreeOneCount f hf I p) ≤ f.natDegree := by
  classical
  letI := fiberAlgebra_artinian f hf
  letI := Fintype.ofFinite (MaximalSpectrum (fiberAlgebra f))
  rw [← fiberFieldDegree_sum f hf hs]
  simp only [finsum_eq_sum_of_fintype]
  apply Finset.sum_le_sum
  intro I _
  unfold fiberDegreeOneCount fiberFieldDegree
  exact @Hilbert326.degreeOneCount_le (fiberField f I) (fiberFieldField f I)
    (fiberField_numberField f hf I) p hp

/-- For the entire prime band, removing all bad primes costs at most
`deg(f) * log |lc(f) * discr(f)|` in the degree-one prime-ideal sum. -/
theorem fiber_rootSum_lower (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree)
    (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) :
    let N := f.leadingCoeff * f.discr
    (∑ p ∈ A, (((∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberDegreeOneCount f hf I p) : ℕ) : ℝ) *
      Real.log (p : ℝ)) - (f.natDegree : ℝ) * Real.log (N.natAbs : ℝ) ≤
      ∑ p ∈ A, (Nat.card {x : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) x = 0} : ℝ) *
        Real.log (p : ℝ) := by
  classical
  let N := f.leadingCoeff * f.discr
  let B : Finset ℕ := A.filter fun p : ℕ => (p : ℤ) ∣ N
  have hN : N ≠ 0 := leadingCoeff_mul_discr_ne_zero f hn hs
  let a (p : ℕ) : ℝ := ((∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberDegreeOneCount f hf I p) : ℕ)
  let r (p : ℕ) : ℝ := Nat.card {x : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) x = 0}
  have hlog (p : ℕ) (hp : p ∈ A) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (hA p hp).one_lt.le)
  have hb (p : ℕ) (hp : p ∈ A) : a p * Real.log (p : ℝ) ≤
      r p * Real.log (p : ℝ) + (if p ∈ B then (f.natDegree : ℝ) * Real.log (p : ℝ) else 0) := by
    by_cases h : (p : ℤ) ∣ N
    · have hmem : p ∈ B := Finset.mem_filter.mpr ⟨hp, h⟩
      rw [if_pos hmem]
      have ha : a p ≤ (f.natDegree : ℝ) := by
        dsimp only [a]
        exact_mod_cast fiberDegreeOneCount_sum_le f hf hs p (hA p hp)
      have hr : 0 ≤ r p := Nat.cast_nonneg _
      exact (mul_le_mul_of_nonneg_right ha (hlog p hp)).trans
        (le_add_of_nonneg_left (mul_nonneg hr (hlog p hp)))
    · have hmem : p ∉ B := fun he => h (Finset.mem_filter.mp he).2
      have he := goodPrime_rootCard_eq_fiberDegreeOne f hn hs p (hA p hp) h
      have he' : r p = a p := by
        dsimp only [r, a]
        exact_mod_cast he
      rw [he', if_neg hmem, add_zero]
  have hsum := Finset.sum_le_sum hb
  rw [Finset.sum_add_distrib] at hsum
  have hB : (∑ p ∈ A, if p ∈ B then (f.natDegree : ℝ) * Real.log (p : ℝ) else 0) =
      (f.natDegree : ℝ) * ∑ p ∈ B, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    change _ = ∑ p ∈ A.filter (fun p : ℕ => (p : ℤ) ∣ N),
      (f.natDegree : ℝ) * Real.log (p : ℝ)
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    simp [B, hp]
  rw [hB] at hsum
  have hW := badPrimeLogWeight N hN B (fun p hp =>
    ⟨hA p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩)
  have hm := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α := ℝ) f.natDegree)
  change (∑ p ∈ A, a p * Real.log (p : ℝ)) - _ ≤ ∑ p ∈ A, r p * Real.log (p : ℝ)
  linarith

end Hilbert326.Revised
