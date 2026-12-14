module

public import Hilbert326.PrimeTentBridge
public import Hilbert326.PrimitiveReduction

/-! The tent prime weight leaves the sinc residue masses unchanged. It
also leaves the same upper bound for the weight of excluded primes. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Finset Polynomial

/-- The nonnegative logarithmic weight of a prime in the tent band. -/
def tentPrimeLogWeight (x : ℝ) (p : ℕ) : ℝ :=
  Real.log (p : ℝ) * dyadicTentWeight x p

theorem tentPrimeLogWeight_nonneg (x : ℝ) {p : ℕ} (hp : p.Prime) :
    0 ≤ tentPrimeLogWeight x p :=
  mul_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (dyadicTentWeight_nonneg x p)

theorem tentPrimeLogWeight_le_log {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime) :
    tentPrimeLogWeight x p ≤ Real.log (p : ℝ) :=
  mul_le_of_le_one_right (Real.log_nonneg (by exact_mod_cast hp.one_le))
    (dyadicTentWeight_le_one hx p)

/-- The actual root sum in the tent-weighted prime band. -/
def fiberTentRootSum (P : Bivariate) (t : ℤ) (x : ℝ) : ℝ :=
  ∑ p : (dyadicPrimes x),
    (@fiberRoots P p.val ⟨(dyadicPrimes_prime p.property).ne_zero⟩ (t : ZMod p.val) : ℝ) *
      tentPrimeLogWeight x p.val

/-- The geometric point count in the same tent-weighted prime band. -/
def planeTentSum (P : Bivariate) (x : ℝ) : ℝ :=
  ∑ p : (dyadicPrimes x),
    ((@planePoints P p.val ⟨(dyadicPrimes_prime p.property).ne_zero⟩).card : ℝ) /
      p.val * tentPrimeLogWeight x p.val

private theorem summable_tentRootTerm (P : Bivariate) {x T : ℝ} (hT : 1 ≤ T)
    (p : dyadicPrimes x) :
    Summable (fun t : ℤ => sincWeight T t *
      ((@fiberRoots P p.val ⟨(dyadicPrimes_prime p.property).ne_zero⟩ (t : ZMod p.val) : ℝ) *
        tentPrimeLogWeight x p.val)) := by
  let _ : NeZero p.val := ⟨(dyadicPrimes_prime p.property).ne_zero⟩
  have hpW := tentPrimeLogWeight_nonneg x (dyadicPrimes_prime p.property)
  have hw := (hasSum_sincWeight T hT).summable.mul_right
    ((p.val : ℝ) * tentPrimeLogWeight x p.val)
  apply Summable.of_nonneg_of_le (fun t =>
    mul_nonneg (sincWeight_nonneg T t) (mul_nonneg (Nat.cast_nonneg _) hpW)) _ hw
  intro t
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (by exact_mod_cast fiberRoots_le_prime P p.val (t : ZMod p.val)) hpW) (sincWeight_nonneg T t)

theorem summable_sinc_fiberTentRootSum (P : Bivariate) (T x : ℝ) (hT : 1 ≤ T) :
    Summable (fun t : ℤ => sincWeight T t * fiberTentRootSum P t x) := by
  unfold fiberTentRootSum
  simp_rw [Finset.mul_sum]
  exact summable_sum (fun p _ => summable_tentRootTerm P hT p)

/-- The exact weighted root/plane double count with the same squared sinc
as in the sharp-band proof. -/
theorem fiberTentRootSum_sinc (P : Bivariate) (T : ℝ) (hT : 1 ≤ T)
    (x : ℝ) (hx : 0 ≤ x) (hxT : 2*x ≤ T) :
    (∑' t : ℤ, sincWeight T t * fiberTentRootSum P t x) = T*planeTentSum P x := by
  classical
  unfold fiberTentRootSum planeTentSum
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun p _ => summable_tentRootTerm P hT p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp := dyadicPrimes_prime p.property
  let _ : NeZero p.val := ⟨hp.ne_zero⟩
  have hpx := (dyadicPrimes_le hx p.property).trans hxT
  have hmass (b : ZMod p.val) := (hasSum_sincWeight_residue T p.val hp.ne_zero hpx b).tsum_eq
  rw [weighted_finiteFibers (fun t : ℤ => (t : ZMod p.val)) (sincWeight T)
    (fun a : ZMod p.val => (fiberRoots P p.val a : ℝ) * tentPrimeLogWeight x p.val)
    (hasSum_sincWeight T hT).summable (T/p.val) hmass]
  simp only [← Finset.sum_mul, ← Nat.cast_sum, sum_fiberRoots]
  ring

/-- The tent-weighted degree-one sum of one actual specialization field. -/
def fiberFieldTentPrimeSum (f : ℤ[X]) (hf : f ≠ 0) (I : MaximalSpectrum (fiberAlgebra f))
    (x : ℝ) : ℝ := by
  letI := fiberFieldField f I
  letI := fiberField_numberField f hf I
  exact degreeOneTentPrimeSum (fiberField f I) x

private theorem fiberFieldTentPrimeSum_exchange (f : ℤ[X]) (hf : f ≠ 0) (x : ℝ) :
    (∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberFieldTentPrimeSum f hf I x) =
      ∑ p ∈ dyadicPrimes x,
        (((∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberDegreeOneCount f hf I p) : ℕ) : ℝ) *
          tentPrimeLogWeight x p := by
  classical
  let _ := fiberAlgebra_artinian f hf
  let _ := Fintype.ofFinite (MaximalSpectrum (fiberAlgebra f))
  simp only [finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

/-- At a good prime the root count is exact. At a bad prime the tent weight
is bounded by the usual logarithmic weight. -/
private theorem fiberTentRootSum_lower_aux (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) {x : ℝ} (hx : 0 ≤ x) :
    (∑ p ∈ dyadicPrimes x,
      (((∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberDegreeOneCount f hf I p) : ℕ) : ℝ) *
        tentPrimeLogWeight x p) -
      (f.natDegree : ℝ) * Real.log ((f.leadingCoeff * f.discr).natAbs : ℝ) ≤
    ∑ p ∈ dyadicPrimes x,
      (Nat.card {a : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) a = 0} : ℝ) *
        tentPrimeLogWeight x p := by
  classical
  let N := f.leadingCoeff * f.discr
  let A := dyadicPrimes x
  let B := A.filter (fun p : ℕ => (p : ℤ) ∣ N)
  have hN : N ≠ 0 := leadingCoeff_mul_discr_ne_zero f hn hs
  let a (p : ℕ) : ℝ := ((∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberDegreeOneCount f hf I p) : ℕ)
  let r (p : ℕ) : ℝ := Nat.card {y : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) y = 0}
  have hterm (p : ℕ) (hp : p ∈ A) :
      a p * tentPrimeLogWeight x p ≤ r p * tentPrimeLogWeight x p +
        if p ∈ B then (f.natDegree : ℝ) * Real.log (p : ℝ) else 0 := by
    have hp' := dyadicPrimes_prime hp
    by_cases hdvd : (p : ℤ) ∣ N
    · have hmem : p ∈ B := mem_filter.mpr ⟨hp, hdvd⟩
      rw [ite_eq_left hmem]
      have ha : a p ≤ (f.natDegree : ℝ) := by
        dsimp only [a]
        exact_mod_cast fiberDegreeOneCount_sum_le f hf hs p hp'
      have hw₀ := tentPrimeLogWeight_nonneg x hp'
      have hw := tentPrimeLogWeight_le_log hx hp'
      exact (mul_le_mul ha hw hw₀ (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hw₀))
    · have hmem : p ∉ B := fun he => hdvd (mem_filter.mp he).2
      have he := goodPrime_rootCard_eq_fiberDegreeOne f hn hs p hp' hdvd
      have he' : r p = a p := by dsimp only [r, a]; exact_mod_cast he
      rw [he', ite_eq_right hmem, add_zero]
  have hsum := sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum
  have hB : (∑ p ∈ A, if p ∈ B then (f.natDegree : ℝ) * Real.log (p : ℝ) else 0) =
      (f.natDegree : ℝ) * ∑ p ∈ B, Real.log (p : ℝ) := by
    rw [Finset.mul_sum]
    change _ = ∑ p ∈ A.filter (fun p : ℕ => (p : ℤ) ∣ N),
      (f.natDegree : ℝ) * Real.log (p : ℝ)
    rw [Finset.sum_filter]
    exact sum_congr rfl (fun p hp => by simp [B, hp])
  rw [hB] at hsum
  have hW := badPrimeLogWeight N hN B
    (fun p hp => ⟨dyadicPrimes_prime (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
  have hm := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α := ℝ) f.natDegree)
  change (∑ p ∈ A, a p * tentPrimeLogWeight x p) - _ ≤ ∑ p ∈ A, r p * tentPrimeLogWeight x p
  linarith only [hsum, hm]

/-- The actual specialization fiber comparison for the tent prime band. -/
theorem fiberTentRootSum_lower (P : Bivariate) (hi : Irreducible (genericFiber P))
    (hy : 0 < yDegree P) (t : ℤ) (ht : t ∉ discardSet P) {x : ℝ} (hx : 0 ≤ x) :
    let f := specializeInt (primitiveFiber P) t
    ∃ hf : f ≠ 0,
      (∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberFieldTentPrimeSum f hf I x) -
        (f.natDegree : ℝ) * (20 * (P.totalDegree : ℝ)^2 *
          (complexity P + Real.log (2 + |(t : ℝ)|))) ≤
          fiberTentRootSum (primitiveFiber P) t x := by
  classical
  let F := primitiveFiber P
  let f := specializeInt F t
  obtain ⟨hd, _⟩ := specializeInt_off_discardSet P hi hy t ht
  have hn : 0 < f.natDegree := hd.symm ▸ hy
  have hf : f ≠ 0 := by intro h; simp [h] at hn
  have hs : (f.map (Int.castRingHom ℚ)).Separable := by
    change ((specializeInt F t).map (Int.castRingHom ℚ)).Separable
    rw [specializeInt_map_rat]
    exact (specialize_off_discardSet P hi t ht).2.2
  refine ⟨hf, ?_⟩
  rw [fiberFieldTentPrimeSum_exchange]
  have h := fiberTentRootSum_lower_aux f hf hn hs hx
  have hlog : Real.log ((f.leadingCoeff * f.discr).natAbs : ℝ) ≤
      20 * (P.totalDegree : ℝ)^2 * (complexity P + Real.log (2 + |(t : ℝ)|)) := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    exact specializeInt_discr_budget P hi hy t ht
  have hsum : fiberTentRootSum F t x =
      ∑ p ∈ dyadicPrimes x, (Nat.card {a : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) a = 0} : ℝ) *
        tentPrimeLogWeight x p := by
    unfold fiberTentRootSum
    conv_rhs => rw [← Finset.sum_attach (dyadicPrimes x)]
    change ∑ p ∈ (dyadicPrimes x).attach, _ = ∑ p ∈ (dyadicPrimes x).attach, _
    refine Finset.sum_congr rfl fun p _ => ?_
    exact congrArg (fun n : ℕ => (n : ℝ) * tentPrimeLogWeight x p.val)
      (@fiberRoots_eq_specializeInt F p.val ⟨(dyadicPrimes_prime p.property).ne_zero⟩ t)
  rw [← hsum] at h
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)) _).trans h

/-- Pointwise good reduction implies the plane tent-band estimate, with
the same upper bounds for the geometric error and for the excluded primes. -/
theorem planeTentSum_le_of_good_reduction
    (P : Bivariate) (hP : asY P ≠ 0) (K : Type) [Field K] [NumberField K]
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {A : ℝ} (hA : 0 ≤ A)
    {x : ℝ} (hx : 3 ≤ x)
    (hGood : ∀ (p : ℕ) (hp : p.Prime), p ∉ S →
      ((@planePoints (primitiveFiber P) p ⟨hp.ne_zero⟩).card : ℝ) ≤
        (degreeOneCount K p : ℝ) * p + A * (P.totalDegree : ℝ)^2 * Real.sqrt p) :
    planeTentSum (primitiveFiber P) x ≤ degreeOneTentPrimeSum K x +
      3*A*(P.totalDegree : ℝ)^2*Real.sqrt x*Real.log (2*x) +
      (P.totalDegree : ℝ) * ∑ p ∈ S, Real.log (p : ℝ) := by
  classical
  let B := dyadicPrimes x
  let C := A*(P.totalDegree : ℝ)^2
  let D := C/Real.sqrt x*Real.log (2*x)
  let bad := B.filter (· ∈ S)
  have hx₀ : 0 < x := by linarith
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx₀
  have hC : 0 ≤ C := mul_nonneg hA (sq_nonneg _)
  have hD : 0 ≤ D := mul_nonneg (div_nonneg hC hsx.le) (Real.log_nonneg (by linarith))
  have hbcard : (B.card : ℝ) ≤ 3*x := by
    have H : B ⊆ range (⌊2*x⌋₊+1) := by
      intro p hp
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.le_of_mem_primesLE (mem_filter.mp hp).1))
    have H' : (B.card : ℝ) ≤ (⌊2*x⌋₊ : ℝ) + 1 := by
      exact_mod_cast (card_le_card H).trans_eq (card_range _)
    linarith [Nat.floor_le (show 0 ≤ 2*x by linarith)]
  let pointDensity (p : B) : ℝ :=
    ((@planePoints (primitiveFiber P) p.val ⟨(dyadicPrimes_prime p.property).ne_zero⟩).card : ℝ) /
      p.val
  have hterm (p : B) : pointDensity p * tentPrimeLogWeight x p.val ≤
      (degreeOneCount K p.val : ℝ) * tentPrimeLogWeight x p.val + D +
        if p.val ∈ S then (P.totalDegree : ℝ) * Real.log (p.val : ℝ) else 0 := by
    have hp := dyadicPrimes_prime p.property
    have hp₀ : 0 < (p.val : ℝ) := by exact_mod_cast hp.pos
    have hw₀ := tentPrimeLogWeight_nonneg x hp
    have hw := tentPrimeLogWeight_le_log hx₀.le hp
    by_cases hm : p.val ∈ S
    · rw [ite_eq_left hm]
      have h := primitiveFiber_planePoints_card_le P hP p.val hp
      have h' : pointDensity p ≤ P.totalDegree := (div_le_iff₀ hp₀).mpr (by exact_mod_cast h)
      exact (mul_le_mul h' hw hw₀ (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_left (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hw₀) hD))
    · rw [ite_eq_right hm, add_zero]
      have hs := Real.sqrt_pos.2 hp₀
      have hxp : x ≤ (p.val : ℝ) := (mem_filter.mp p.property).2.le
      have hlogle := Real.log_le_log hp₀ (dyadicPrimes_le hx₀.le p.property)
      have Hp : pointDensity p ≤ (degreeOneCount K p.val : ℝ) + C/Real.sqrt p.val := by
        apply (div_le_iff₀ hp₀).mpr
        have hmulp : C/Real.sqrt p.val * p.val = C * Real.sqrt p.val := by
          calc
            _ = C/Real.sqrt p.val * (Real.sqrt p.val * Real.sqrt p.val) := by
              rw [Real.mul_self_sqrt hp₀.le]
            _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']
        rw [add_mul, hmulp]
        exact hGood p.val hp hm
      have htermW : C/Real.sqrt p.val * tentPrimeLogWeight x p.val ≤ D :=
        mul_le_mul (div_le_div_of_nonneg_left hC hsx (Real.sqrt_le_sqrt hxp))
          (hw.trans hlogle) hw₀ (div_nonneg hC hsx.le)
      exact (mul_le_mul_of_nonneg_right Hp hw₀).trans
        (by rw [add_mul]; exact add_le_add le_rfl htermW)
  have hbad : (∑ p ∈ bad, Real.log (p : ℝ)) ≤ ∑ p ∈ S, Real.log (p : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
      (fun p hp _ => Real.log_nonneg (by exact_mod_cast (hS p hp).one_le))
  have hDsum : (B.card : ℝ)*D ≤ 3*A*(P.totalDegree : ℝ)^2*Real.sqrt x*Real.log (2*x) := by
    calc
      _ ≤ (3*x)*D := mul_le_mul_of_nonneg_right hbcard hD
      _ = _ := by
        have hdiv : x/Real.sqrt x = Real.sqrt x :=
          (div_eq_iff hsx.ne').mpr (Real.mul_self_sqrt hx₀.le).symm
        dsimp only [D, C]
        calc
          _ = 3*A*(P.totalDegree : ℝ)^2*(x/Real.sqrt x)*Real.log (2*x) := by ring
          _ = _ := by rw [hdiv]
  have hsum := sum_le_sum (s := Finset.univ) (fun p _ => hterm p)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_coe] at hsum
  have hbaseline :
      (∑ p : B, (degreeOneCount K p.val : ℝ)*tentPrimeLogWeight x p.val) =
        degreeOneTentPrimeSum K x :=
    Finset.sum_coe_sort B (fun p : ℕ => (degreeOneCount K p : ℝ)*tentPrimeLogWeight x p)
  have hbadSum : (∑ p : B, if p.val ∈ S then (P.totalDegree : ℝ)*Real.log (p.val : ℝ)
        else 0) = (P.totalDegree : ℝ)*∑ p ∈ bad, Real.log (p : ℝ) := by
    rw [Finset.sum_coe_sort B (fun p : ℕ => if p ∈ S then (P.totalDegree : ℝ)*Real.log (p : ℝ)
      else 0), Finset.mul_sum, Finset.sum_filter]
  rw [hbaseline, hbadSum] at hsum
  exact hsum.trans (add_le_add (add_le_add le_rfl hDsum)
    (mul_le_mul_of_nonneg_left hbad (Nat.cast_nonneg _)))

end Hilbert326.Revised
