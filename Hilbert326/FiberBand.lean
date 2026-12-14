module

public import Hilbert326.FiberPrimeComparison
public import Hilbert326.FiberFactors
public import Hilbert326.SincResidues

/-! The arithmetic comparison for the manuscript's actual dyadic prime band.
No analytic estimate is used in this module. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial Finset

/-- The rational primes in the real interval `(x, 2x]`. -/
def dyadicPrimes (x : ℝ) : Finset ℕ := ⌊2 * x⌋₊.primesLE.filter fun (p : ℕ) => x < (p : ℝ)

theorem dyadicPrimes_prime {x : ℝ} {p : ℕ} (h : p ∈ dyadicPrimes x) : p.Prime :=
  Nat.prime_of_mem_primesLE (Finset.mem_filter.mp h).1

/-- The actual dyadic root sum of the primitive curve at an integral parameter. -/
def fiberBandRootSum (P : Bivariate) (t : ℤ) (x : ℝ) : ℝ :=
  ∑ p : (dyadicPrimes x),
    (@fiberRoots P p.val ⟨(dyadicPrimes_prime p.property).ne_zero⟩ (t : ZMod p.val) : ℝ) *
      Real.log (p.val : ℝ)

/-- The degree-one prime sum of the actual component field. -/
def fiberFieldPrimeSum (f : ℤ[X]) (hf : f ≠ 0) (I : MaximalSpectrum (fiberAlgebra f))
    (x : ℝ) : ℝ := by
  letI := fiberFieldField f I
  letI := fiberField_numberField f hf I
  exact degreeOnePrimeSum (fiberField f I) x

/-- Exchange the finite prime sum and the finite number-field component sum. -/
theorem fiberFieldPrimeSum_exchange (f : ℤ[X]) (hf : f ≠ 0) (x : ℝ) :
    (∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberFieldPrimeSum f hf I x) =
      ∑ p ∈ dyadicPrimes x,
        (((∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberDegreeOneCount f hf I p) : ℕ) : ℝ) *
          Real.log (p : ℝ) := by
  classical
  let := fiberAlgebra_artinian f hf
  let := Fintype.ofFinite (MaximalSpectrum (fiberAlgebra f))
  simp only [finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

/-- Off the actual discard set, the weighted root sum is bounded from below by
actual degree-one prime sums, minus the explicit bad-prime budget. -/
theorem fiberBandRootSum_lower (P : Bivariate) (hi : Irreducible (genericFiber P))
    (hy : 0 < yDegree P) (t : ℤ) (ht : t ∉ discardSet P) (x : ℝ) :
    let f := specializeInt (primitiveFiber P) t
    ∃ hf : f ≠ 0,
      (∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberFieldPrimeSum f hf I x) -
        (f.natDegree : ℝ) * (20 * (P.totalDegree : ℝ)^2 *
          (complexity P + Real.log (2 + |(t : ℝ)|))) ≤
          fiberBandRootSum (primitiveFiber P) t x := by
  classical
  let F := primitiveFiber P
  let f := specializeInt F t
  obtain ⟨hd, hN⟩ := specializeInt_off_discardSet P hi hy t ht
  have hn : 0 < f.natDegree := hd.symm ▸ hy
  have hf : f ≠ 0 := by intro h; simp [h] at hn
  have hs : (f.map (Int.castRingHom ℚ)).Separable := by
    change ((specializeInt F t).map (Int.castRingHom ℚ)).Separable
    rw [specializeInt_map_rat]
    exact (specialize_off_discardSet P hi t ht).2.2
  refine ⟨hf, ?_⟩
  rw [fiberFieldPrimeSum_exchange]
  have h := fiber_rootSum_lower f hf hn hs (dyadicPrimes x) (fun _ => dyadicPrimes_prime)
  have hlog : Real.log ((f.leadingCoeff * f.discr).natAbs : ℝ) ≤
      20 * (P.totalDegree : ℝ)^2 * (complexity P + Real.log (2 + |(t : ℝ)|)) := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    exact specializeInt_discr_budget P hi hy t ht
  have hsum : fiberBandRootSum F t x =
      ∑ p ∈ dyadicPrimes x, (Nat.card {a : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) a = 0} : ℝ) *
        Real.log (p : ℝ) := by
    unfold fiberBandRootSum
    conv_rhs => rw [← Finset.sum_attach (dyadicPrimes x)]
    change ∑ p ∈ (dyadicPrimes x).attach, _ = ∑ p ∈ (dyadicPrimes x).attach, _
    apply Finset.sum_congr rfl
    intro p _
    exact congrArg (fun n : ℕ => (n : ℝ) * Real.log (p.val : ℝ))
      (@fiberRoots_eq_specializeInt F p.val ⟨(dyadicPrimes_prime p.property).ne_zero⟩ t)
  rw [← hsum] at h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) _).trans h

/-- Every prime in the dyadic band is at most `2x`. -/
theorem dyadicPrimes_le {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p ∈ dyadicPrimes x) :
    (p : ℝ) ≤ 2*x := by
  have h : (p : ℝ) ≤ (⌊2*x⌋₊ : ℝ) := by
    exact_mod_cast Nat.le_of_mem_primesLE (Finset.mem_filter.mp hp).1
  exact h.trans (Nat.floor_le (by linarith))

/-- The geometric prime average with the identical finite prime band. -/
def planeBandSum (P : Bivariate) (x : ℝ) : ℝ :=
  ∑ p : (dyadicPrimes x),
    ((@planePoints P p.val ⟨(dyadicPrimes_prime p.property).ne_zero⟩).card : ℝ) /
      p.val * Real.log (p.val : ℝ)

/-- Directly on the actual integer root sums, the squared-sinc average equals
the matching plane-point average. -/
theorem fiberBandRootSum_sinc (P : Bivariate) (T : ℝ) (hT : 1 ≤ T)
    (x : ℝ) (hx : 0 ≤ x) (hxT : 2*x ≤ T) :
    (∑' t : ℤ, sincWeight T t * fiberBandRootSum P t x) = T * planeBandSum P x := by
  classical
  have hA : ∀ p ∈ dyadicPrimes x, p ≠ 0 := fun p hp => (dyadicPrimes_prime hp).ne_zero
  have hAT : ∀ p ∈ dyadicPrimes x, (p : ℝ) ≤ T := fun p hp => (dyadicPrimes_le hx hp).trans hxT
  have h := sincWeightedRootSum P (dyadicPrimes x) hA T hT hAT
  have he (t : ℤ) : fiberBandRootSum P t x =
      ∑ p : (dyadicPrimes x).attach, (@fiberRoots P p.1.1 ⟨hA p.1.1 p.1.2⟩
        (t : ZMod p.1.1) : ℝ) * Real.log (p.1.1 : ℝ) := by
    unfold fiberBandRootSum
    rw [Finset.univ_eq_attach]
    rw [← Finset.sum_coe_sort]
  have hg : planeBandSum P x =
      ∑ p : (dyadicPrimes x).attach, ((@planePoints P p.1.1 ⟨hA p.1.1 p.1.2⟩).card : ℝ) /
        p.1.1 * Real.log (p.1.1 : ℝ) := by
    unfold planeBandSum
    rw [Finset.univ_eq_attach]
    rw [← Finset.sum_coe_sort]
  simp_rw [he, hg]
  exact h

/-- The actual root count is always between zero and the field cardinality,
including a fiber that reduces to the zero polynomial. -/
theorem fiberRoots_le_prime (P : Bivariate) (p : ℕ) [NeZero p] (a : ZMod p) :
    fiberRoots P p a ≤ p := by
  classical
  unfold fiberRoots
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Absolute convergence of the sinc root average, without nonzero fibers or
any arithmetic estimate. -/
theorem summable_sinc_fiberBandRootSum (P : Bivariate) (x T : ℝ) (hT : 1 ≤ T) :
    Summable (fun t : ℤ => sincWeight T t * fiberBandRootSum P t x) := by
  classical
  unfold fiberBandRootSum
  simp_rw [Finset.mul_sum]
  apply summable_sum
  intro p _
  haveI : NeZero p.val := ⟨(dyadicPrimes_prime p.property).ne_zero⟩
  have hlog : 0 ≤ Real.log (p.val : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (dyadicPrimes_prime p.property).one_le)
  have hw := (hasSum_sincWeight T hT).summable.mul_right
    ((p.val : ℝ) * Real.log (p.val : ℝ))
  apply Summable.of_nonneg_of_le (fun t =>
    mul_nonneg (sincWeight_nonneg T t) (mul_nonneg (Nat.cast_nonneg _) hlog)) (fun t => ?_) hw
  have hroot : (fiberRoots P p.val (t : ZMod p.val) : ℝ) ≤ (p.val : ℝ) := by
    exact_mod_cast fiberRoots_le_prime P p.val (t : ZMod p.val)
  nlinarith [sincWeight_nonneg T t, mul_le_mul_of_nonneg_right hroot hlog]

end Hilbert326.Revised
