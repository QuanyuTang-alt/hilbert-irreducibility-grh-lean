module

public import Hilbert326.ActualCoefficientDiscriminant
public import Hilbert326.FiberBand
public import Hilbert326.RevisedSmallInterval
public import Hilbert326.SincMoment
public import Hilbert326.WeightedComparison

/-! The final double-counting deduction in the manuscript. The two prime-band
estimates are intermediate inputs and have to be proved separately. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Finset

/-- Apply a field-indexed average to an actual component of the specialization algebra. -/
@[expose] def numberFieldFiberSum
    (primeSum : ∀ (K : Type) [Field K] [NumberField K], ℝ → ℝ)
    (f : Polynomial ℤ) (hf : f ≠ 0) (I : MaximalSpectrum (fiberAlgebra f)) (x : ℝ) : ℝ := by
  letI := fiberFieldField f I
  letI := fiberField_numberField f hf I
  exact primeSum (fiberField f I) x

set_option maxHeartbeats 1200000 in
/-- Sum the field-by-field lower estimates and the explicit root comparison
using the actual degrees and discriminants of the specialization factors. -/
theorem fiber_band_lower_of_normalized_field_estimate
    (primeSum : ∀ (K : Type) [Field K] [NumberField K], ℝ → ℝ)
    (rootSum : Bivariate → ℤ → ℝ → ℝ)
    {A localConstant : ℝ} (hA : 0 ≤ A) (hLocal : 0 ≤ localConstant)
    (primeEstimate : ∀ (K : Type) [Field K] [NumberField K],
      (∀ (Z : ℂ → ℂ), IsDedekindZeta K Z → ∀ s : ℂ,
        0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2) →
      ∀ x : ℝ, 3 ≤ x →
        x - A * (Real.log |(NumberField.discr K : ℝ)| +
          (Module.finrank ℚ K : ℝ) * Real.log (2*x)) * (Real.sqrt x * Real.log (2*x)) ≤
          primeSum K x)
    (rootEstimate : ∀ (P : Bivariate), 0 < yDegree P → Irreducible (genericFiber P) →
      ∀ (t : ℤ), t ∉ discardSet P → ∀ (x : ℝ), 3 ≤ x →
        let f := specializeInt (primitiveFiber P) t
        ∃ hf : f ≠ 0,
          (∑ᶠ I : MaximalSpectrum (fiberAlgebra f), numberFieldFiberSum primeSum f hf I x) -
            (f.natDegree : ℝ) * (localConstant * (P.totalDegree : ℝ)^2 *
              (complexity P + Real.log (2+|(t:ℝ)|))) ≤ rootSum (primitiveFiber P) t x)
    (P : Bivariate) (hY : 0 < yDegree P) (hI : Irreducible (genericFiber P))
    (hGRH : BoundedGRH P.totalDegree) (x : ℝ) (hx : 3 ≤ x) (t : ℤ) (ht : t ∉ discardSet P) :
    ((specializationFactors P t).card : ℝ) * x -
      (21*A + localConstant) * (P.totalDegree : ℝ)^2 *
        (complexity P + Real.log (2*x) + Real.log (2+|(t:ℝ)|)) *
        (Real.sqrt x * Real.log (2*x) + (P.totalDegree : ℝ)) ≤
      rootSum (primitiveFiber P) t x := by
  classical
  let f := specializeInt (primitiveFiber P) t
  obtain ⟨hf, hroot⟩ := rootEstimate P hY hI t ht x hx
  obtain ⟨_, hdiscr, _⟩ := specializeInt_field_and_prime_budget P hI hY t ht
  let I := MaximalSpectrum (fiberAlgebra f)
  let _ := fiberAlgebra_artinian f hf
  let _ : Fintype I := Fintype.ofFinite I
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    rw [specializeInt_map_rat]
    exact (specialize_off_discardSet P hI t ht).2.2
  have hn : f.natDegree = yDegree P := (specializeInt_off_discardSet P hI hY t ht).1
  have hnd : f.natDegree ≤ P.totalDegree := hn.trans_le (nested_outer_degree_le P)
  let componentDegree (j : I) : ℕ := by
    letI := fiberFieldField f j
    letI := fiberField_numberField f hf j
    let F : Algebra ℚ (fiberField f j) := DivisionRing.toRatAlgebra
    exact @Module.finrank ℚ (fiberField f j) _ _ F.toModule
  have hsumDeg : ∑ j : I, componentDegree j = f.natDegree := by
    have hsum := fiberField_sum_finrank f hf hsep.squarefree
    rw [finsum_eq_sum_of_fintype] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    let _ := fiberFieldField f j
    let _ := fiberField_numberField f hf j
    let Q : Algebra ℚ (fiberField f j) := Ideal.instAlgebraQuotient ℚ j.asIdeal
    let F : Algebra ℚ (fiberField f j) := DivisionRing.toRatAlgebra
    change @Module.finrank ℚ (fiberField f j) _ _ F.toModule =
      @Module.finrank ℚ (fiberField f j) _ _ Q.toModule
    rw [Subsingleton.elim F Q]
  have hsumDegR : ∑ j : I, (componentDegree j : ℝ) = (f.natDegree : ℝ) := by
    exact_mod_cast hsumDeg
  have hcard : Fintype.card I = (specializationFactors P t).card := by
    rw [← Nat.card_eq_fintype_card]
    exact (specializationFactors_card_fiberAlgebra P hI hY t ht).symm
  let L := Real.log (2*x)
  let q := Real.sqrt x * L
  let d : ℝ := P.totalDegree
  let B₀ := complexity P + Real.log (2+|(t:ℝ)|)
  let B := complexity P + L + Real.log (2+|(t:ℝ)|)
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hq : 0 ≤ q := mul_nonneg (Real.sqrt_nonneg _) hL
  obtain ⟨hd, _, hM⟩ := original_degree_complexity P hY
  have hd₁ : 1 ≤ d := by dsimp [d]; exact_mod_cast hd
  have hndR : (f.natDegree : ℝ) ≤ d := by dsimp [d]; exact_mod_cast hnd
  have hB₀ : 0 ≤ B₀ := by
    dsimp [B₀]
    exact add_nonneg (by linarith) (Real.log_nonneg (by linarith [abs_nonneg (t:ℝ)]))
  have hB₀B : B₀ ≤ B := by dsimp [B₀, B]; linarith
  have hLB : L ≤ B := by dsimp [B₀, B] at *; linarith
  have hB : 0 ≤ B := hB₀.trans hB₀B
  let D := ∑ j : I, Real.log |(fiberFieldDiscr f hf j : ℝ)|
  have hsumField : ((specializationFactors P t).card : ℝ)*x -
      A*(D + (f.natDegree:ℝ)*L)*q ≤ ∑ j : I, numberFieldFiberSum primeSum f hf j x := by
    have hterm (j : I) : x - A*(Real.log |(fiberFieldDiscr f hf j : ℝ)| +
        (componentDegree j : ℝ)*L)*q ≤ numberFieldFiberSum primeSum f hf j x := by
      let _ := fiberFieldField f j
      let _ := fiberField_numberField f hf j
      have hj : ∀ Z : ℂ → ℂ, IsDedekindZeta (fiberField f j) Z → ∀ s : ℂ,
          0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2 := by
        apply hGRH (fiberField f j)
        change componentDegree j ≤ P.totalDegree
        rw [← hsumDeg] at hnd
        exact (Finset.single_le_sum (fun j _ => Nat.zero_le (componentDegree j))
          (Finset.mem_univ j)).trans hnd
      exact primeEstimate (fiberField f j) hj x hx
    calc
      _ = ∑ j : I, (x - A*(Real.log |(fiberFieldDiscr f hf j : ℝ)| +
          (componentDegree j : ℝ)*L)*q) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
        rw [hcard, hsumDegR]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hterm j)
  have hD : D ≤ 20*d^2*B := by
    simp only [finsum_eq_sum_of_fintype] at hdiscr
    exact hdiscr.trans (mul_le_mul_of_nonneg_left hB₀B (by positivity))
  have hdSq : d ≤ d^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ d-1) (by linarith : 0 ≤ d)]
  have hsumBound : D + (f.natDegree:ℝ)*L ≤ 21*d^2*B := by
    have hdegL : (f.natDegree:ℝ)*L ≤ d^2*B :=
      mul_le_mul (hndR.trans hdSq) hLB hL (sq_nonneg d)
    linarith
  have hrootError : (f.natDegree:ℝ)*(localConstant*d^2*B₀) ≤ localConstant*d^2*B*d := calc
    _ ≤ d*(localConstant*d^2*B) := mul_le_mul hndR
      (mul_le_mul_of_nonneg_left hB₀B (by positivity)) (by positivity) (by positivity)
    _ = _ := mul_comm _ _
  have hexpense : A*(D + (f.natDegree:ℝ)*L)*q + (f.natDegree:ℝ)*(localConstant*d^2*B₀) ≤
      (21*A + localConstant)*d^2*B*(q+d) := calc
    _ ≤ A*(21*d^2*B)*q + localConstant*d^2*B*d := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumBound hA) hq) hrootError
    _ = (21*A)*(d^2*B*q) + localConstant*(d^2*B*d) := by ring
    _ ≤ (21*A+localConstant)*(d^2*B*q) + (21*A+localConstant)*(d^2*B*d) :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by ring
  simp only [finsum_eq_sum_of_fintype] at hroot
  change ((specializationFactors P t).card : ℝ)*x - (21*A+localConstant)*d^2*B*(q+d) ≤ _
  calc
    _ ≤ _ - (A*(D + (f.natDegree:ℝ)*L)*q + (f.natDegree:ℝ)*(localConstant*d^2*B₀)) :=
      sub_le_sub_left hexpense _
    _ = _ - A*(D + (f.natDegree:ℝ)*L)*q - (f.natDegree:ℝ)*(localConstant*d^2*B₀) := by ring
    _ ≤ (∑ j : I, numberFieldFiberSum primeSum f hf j x) - (f.natDegree:ℝ)*(localConstant*d^2*B₀) :=
      sub_le_sub_right hsumField _
    _ ≤ _ := hroot

/-- The sharp-band specialization of the field-by-field estimate. -/
theorem fiber_band_lower_of_degree_one_estimate
    {A : ℝ} (hA : 0 ≤ A)
    (primeEstimate : ∀ (K : Type) [Field K] [NumberField K],
      (∀ (Z : ℂ → ℂ), IsDedekindZeta K Z → ∀ s : ℂ,
        0 < s.re → s.re < 1 → Z s = 0 → s.re = 1/2) →
      ∀ x : ℝ, 3 ≤ x →
        x - A * (Real.log |(NumberField.discr K : ℝ)| +
          (Module.finrank ℚ K : ℝ) * Real.log (2*x)) * (Real.sqrt x * Real.log (2*x)) ≤
          degreeOnePrimeSum K x)
    (P : Bivariate) (hY : 0 < yDegree P) (hI : Irreducible (genericFiber P))
    (hGRH : BoundedGRH P.totalDegree) (x : ℝ) (hx : 3 ≤ x) (t : ℤ) (ht : t ∉ discardSet P) :
    ((specializationFactors P t).card : ℝ) * x -
      (21*A + 20) * (P.totalDegree : ℝ)^2 *
        (complexity P + Real.log (2*x) + Real.log (2+|(t:ℝ)|)) *
        (Real.sqrt x * Real.log (2*x) + (P.totalDegree : ℝ)) ≤
      fiberBandRootSum (primitiveFiber P) t x := by
  apply fiber_band_lower_of_normalized_field_estimate degreeOnePrimeSum fiberBandRootSum
    hA (show (0 : ℝ) ≤ 20 by norm_num) primeEstimate _ P hY hI hGRH x hx t ht
  intro P hY hI t ht x _
  exact fiberBandRootSum_lower P hI hY t ht x

set_option maxHeartbeats 1200000 in
/-- Assemble the two prime-band inequalities once a nonnegative root sum
and its sinc plane average have been identified. The main term in the
prime band is normalized to x. -/
theorem exceptional_of_weighted_prime_band_estimates
    (rootSum : Bivariate → ℤ → ℝ → ℝ) (planeSum : Bivariate → ℝ → ℝ)
    (rootSum_nonneg : ∀ P t x, 0 ≤ rootSum P t x)
    (summable_rootSum : ∀ P T x, 1 ≤ T →
      Summable (fun t : ℤ => sincWeight T t * rootSum P t x))
    (interchange : ∀ P T x, 1 ≤ T → 0 ≤ x → 2*x ≤ T →
      (∑' t : ℤ, sincWeight T t * rootSum P t x) = T * planeSum P x)
    {A : ℝ} (hA : 0 ≤ A)
    (fiberEstimate : ∀ (P : Bivariate), 0 < yDegree P →
      Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
      ∀ (x : ℝ), 3 ≤ x → ∀ (t : ℤ), t ∉ discardSet P →
        ((specializationFactors P t).card : ℝ) * x -
          A * (P.totalDegree : ℝ)^2 *
            (complexity P + Real.log (2*x) + Real.log (2+|(t:ℝ)|)) *
            (Real.sqrt x * Real.log (2*x) + (P.totalDegree : ℝ)) ≤
          rootSum (primitiveFiber P) t x)
    (curveEstimate : ∀ (P : Bivariate), 0 < yDegree P →
      Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
      ∀ (x : ℝ), 3 ≤ x →
        planeSum (primitiveFiber P) x ≤ x +
          A * (P.totalDegree : ℝ)^2 * (complexity P + Real.log (2*x)) *
            (Real.sqrt x * Real.log (2*x) + (P.totalDegree : ℝ))) :
    ExceptionalStatement := by
  classical
  obtain ⟨C, hC, hMoment⟩ := sincWeight_moment
  let c : ℝ := 4 / Real.pi^2
  have hc : 0 < c := by dsimp [c]; positivity
  let K := 4 + (4 + 4*A*(1+C))/c
  have hK : 4 ≤ K := by dsimp [K]; apply le_add_of_nonneg_right; positivity
  refine ⟨K, by linarith, ?_⟩
  intro P hY hI hGRH T hT
  obtain ⟨hd, _, hM⟩ := original_degree_complexity P hY
  let d : ℝ := P.totalDegree
  let M : ℝ := complexity P
  let L := Real.log (2*(T:ℝ))
  let scale := exceptionScale P T
  have hd1 : 1 ≤ d := by dsimp [d]; exact_mod_cast hd
  have hTr : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hTr0 : (0:ℝ) ≤ T := by positivity
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hscale0 : 0 ≤ scale := by
    change 0 ≤ Real.sqrt (T:ℝ) * d^2 * (M+L) * L
    exact mul_nonneg (mul_nonneg (by positivity) (by dsimp [M]; linarith)) hL0
  by_cases hsmall : T ≤ max 12 (4 * P.totalDegree^2)
  · exact (small_interval P T hT hd hM hsmall).trans
      (mul_le_mul_of_nonneg_right hK hscale0)
  let x : ℝ := (T:ℝ)/4
  have hx : 3 ≤ x := by
    have hT12 : 12 ≤ T := (le_max_left _ _).trans (le_of_not_ge hsmall)
    have hT12' : (12:ℝ) ≤ T := by exact_mod_cast hT12
    dsimp [x]
    linarith
  have hxpos : 0 < x := by linarith
  have hxT : 2*x ≤ (T:ℝ) := by dsimp [x]; linarith
  have hdsqrt : d ≤ Real.sqrt x := by
    have hTd : 4 * P.totalDegree^2 ≤ T := (le_max_right _ _).trans (le_of_not_ge hsmall)
    have hTd' : 4 * d^2 ≤ (T:ℝ) := by dsimp [d]; exact_mod_cast hTd
    dsimp [x] at *
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    linarith
  have hsqrt : 2 * Real.sqrt x = Real.sqrt (T:ℝ) := by
    change 2 * Real.sqrt ((T:ℝ)/4) = _
    rw [Real.sqrt_div hTr0, show Real.sqrt (4:ℝ) = 2 by norm_num]
    ring
  have hlogx : 1 ≤ Real.log (2*x) := by
    have hh := Real.log_le_log (show (0:ℝ) < 4 by norm_num) (show 4 ≤ 2*x by linarith)
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith [Real.log_two_gt_d9]
  have hlog_le : Real.log (2*x) ≤ L :=
    Real.log_le_log (by positivity) (by linarith)
  have hL : 1 ≤ L := hlogx.trans hlog_le
  have hM₀ : 0 ≤ M := by dsimp [M]; linarith
  have hfactor₀ : 0 ≤ Real.sqrt x * Real.log (2*x) + d :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (by linarith)
  have hfactor : Real.sqrt x * Real.log (2*x) + d ≤ Real.sqrt (T:ℝ) * L := by
    have hfirst := mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg x)
    have hsecond := hdsqrt.trans (le_mul_of_one_le_right (Real.sqrt_nonneg x) hL)
    calc
      _ ≤ Real.sqrt x * L + Real.sqrt x * L := add_le_add hfirst hsecond
      _ = _ := by rw [← hsqrt]; ring
  let W (t : ℤ) := M + L + Real.log (2 + |(t:ℝ)|)
  let E (t : ℤ) := (A*d^2*Real.sqrt (T:ℝ)*L) * W t
  have hW₀ (t : ℤ) : 0 ≤ W t := by
    dsimp [W, M]
    have hlog := Real.log_nonneg (by linarith [abs_nonneg (t:ℝ)] : 1 ≤ 2 + |(t:ℝ)|)
    linarith
  have hE₀ (t : ℤ) : 0 ≤ E t := mul_nonneg (by positivity) (hW₀ t)
  have hEeq (t : ℤ) : sincWeight T t * E t = (A*d^2*Real.sqrt (T:ℝ)*L) *
      (sincWeight T t * W t) := by dsimp [E]; ring
  have hm := hMoment T M hT hM
  have hEsum : Summable (fun t => sincWeight T t * E t) := by
    simp_rw [hEeq]
    exact hm.1.mul_left _
  have hEbound : (∑' t, sincWeight T t * E t) ≤ T * A * C * scale := by
    simp_rw [hEeq]
    rw [hm.1.tsum_mul_left]
    calc
      _ ≤ (A*d^2*Real.sqrt (T:ℝ)*L) * (C*(T:ℝ)*(M+L)) :=
        mul_le_mul_of_nonneg_left hm.2 (by positivity)
      _ = _ := by change _ = (T:ℝ)*A*C*(Real.sqrt (T:ℝ)*d^2*(M+L)*L); ring
  let S := fun t => rootSum (primitiveFiber P) t x
  have hS₀ (t : ℤ) : 0 ≤ S t := rootSum_nonneg (primitiveFiber P) t x
  have hupper : (∑' t, sincWeight T t * S t) ≤ T*x + T*A*scale := by
    rw [interchange _ _ _ hTr hxpos.le hxT]
    have hg := curveEstimate P hY hI hGRH x hx
    have hcomp : A*d^2*(M + Real.log (2*x))*(Real.sqrt x*Real.log (2*x)+d) ≤
        A*scale := calc
      _ ≤ A*d^2*(M+L)*(Real.sqrt (T:ℝ)*L) := mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog_le) (by positivity))
        hfactor hfactor₀ (by positivity)
      _ = A*scale := by change _ = A*(Real.sqrt (T:ℝ)*d^2*(M+L)*L); ring
    calc
      _ ≤ T*(x + A*scale) :=
        mul_le_mul_of_nonneg_left (hg.trans (add_le_add le_rfl hcomp)) hTr0
      _ = _ := by ring
  let D := discardSet P
  let V := (failures P T).map ⟨Int.ofNat, Int.ofNat_injective⟩
  let B := V \ D
  have hmem {t : ℤ} (ht : t ∈ B) : ∃ n : ℕ, n ∈ Icc 1 T ∧ ¬ Good P n ∧ t = n := by
    obtain ⟨n, hn, he⟩ := Finset.mem_map.mp (Finset.mem_sdiff.mp ht).1
    obtain ⟨hnI, hnG⟩ := Finset.mem_filter.mp hn
    exact ⟨n, hnI, hnG, he.symm⟩
  have hB (t : ℤ) (ht : t ∈ B) : c ≤ sincWeight T t := by
    obtain ⟨n, hn, _, rfl⟩ := hmem ht
    exact sincWeight_lower _ _ (by linarith) (by positivity)
      (by exact_mod_cast (Finset.mem_Icc.mp hn).2)
  have hlower (t : ℤ) : x + (if t ∈ B then x else 0) -
      (if t ∈ D then x else 0) - E t ≤ S t := by
    by_cases ht : t ∈ D
    · have hn : t ∉ B := fun hb => (Finset.mem_sdiff.mp hb).2 ht
      simp [ht, hn]
      exact (neg_nonpos.mpr (hE₀ t)).trans (hS₀ t)
    have hfactorCount := specializationFactors_lower P hI hY t ht
    have hf := fiberEstimate P hY hI hGRH x hx t ht
    have herror : A*d^2*(M + Real.log (2*x) + Real.log (2+|(t:ℝ)|)) *
        (Real.sqrt x*Real.log (2*x)+d) ≤ E t := calc
      _ ≤ A*d^2*W t*(Real.sqrt (T:ℝ)*L) := mul_le_mul
        (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hlog_le) le_rfl) (by positivity))
        hfactor hfactor₀ (mul_nonneg (by positivity) (hW₀ t))
      _ = _ := by dsimp [E]; ring
    have hcbase : x + (if t ∈ B then x else 0) ≤ ((specializationFactors P t).card:ℝ)*x := by
      by_cases hbt : t ∈ B
      · obtain ⟨n, _, hbad, rfl⟩ := hmem hbt
        have htwo : (2:ℝ) ≤ (specializationFactors P (n:ℤ)).card := by
          exact_mod_cast hfactorCount.2 hbad
        simp [hbt]
        linarith [mul_le_mul_of_nonneg_right htwo hxpos.le]
      · have hone : (1:ℝ) ≤ (specializationFactors P t).card := by exact_mod_cast hfactorCount.1
        simpa [hbt] using mul_le_mul_of_nonneg_right hone hxpos.le
    simp only [ht, ite_false, sub_zero]
    exact (sub_le_sub hcbase herror).trans hf
  have hw := hasSum_sincWeight T hTr
  have hcount := count_from_weightedComparison (sincWeight T) S E D B hxpos hc
    hw.summable (summable_rootSum _ _ _ hTr) hEsum
    (sincWeight_nonneg T) (sincWeight_le_one T) hw.tsum_eq hB hlower hupper
  have hDas : asY P ≠ 0 := by
    intro h
    exact hI.ne_zero (by simp [genericFiber, h])
  have hD : (D.card:ℝ) ≤ 4*scale := by
    have hDdeg : (D.card:ℝ) ≤ 2*d^2+2*d := by
      dsimp [D, d]
      exact_mod_cast discardSet_card_le P hDas
    have hd2 : d ≤ d^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ d-1) (by linarith : 0 ≤ d)]
    have hsd : d^2 ≤ scale := by
      have hs1 : 1 ≤ Real.sqrt (T:ℝ) := by simpa using Real.sqrt_le_sqrt hTr
      have hmL : 1 ≤ M+L := by dsimp [M]; linarith
      change d^2 ≤ Real.sqrt (T:ℝ)*d^2*(M+L)*L
      calc
        d^2 ≤ Real.sqrt (T:ℝ)*d^2 := by simpa using mul_le_mul_of_nonneg_right hs1 (sq_nonneg d)
        _ ≤ Real.sqrt (T:ℝ)*d^2*(M+L) := le_mul_of_one_le_right (by positivity) hmL
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
    linarith
  have hdivide : (T*A*scale + ∑' t, sincWeight T t * E t) / x ≤
      (4*A*(1+C))*scale := by
    apply (div_le_iff₀ hxpos).2
    have he : (4*A*(1+C))*scale*x = T*A*scale + T*A*C*scale := by dsimp [x]; ring
    rw [he]
    exact add_le_add le_rfl hEbound
  have hBbound : (B.card:ℝ) ≤ ((4+4*A*(1+C))/c)*scale := calc
    _ ≤ ((D.card:ℝ) + (T*A*scale + ∑' t, sincWeight T t * E t) / x) / c := hcount
    _ ≤ (4*scale + (4*A*(1+C))*scale) / c :=
      (div_le_div_iff_of_pos_right hc).2 (add_le_add hD hdivide)
    _ = _ := by ring
  have hAll : ((failures P T).card:ℝ) ≤ (B.card:ℝ) + (D.card:ℝ) := by
    have hsub : V ⊆ V ∪ D := Finset.subset_union_left
    have he := (Finset.card_le_card hsub).trans_eq (Finset.card_sdiff_add_card V D).symm
    simp only [V, Finset.card_map] at he
    exact_mod_cast he
  change ((failures P T).card:ℝ) ≤ K*scale
  calc
    _ ≤ (B.card:ℝ) + (D.card:ℝ) := hAll
    _ ≤ ((4+4*A*(1+C))/c)*scale + 4*scale := add_le_add hBbound hD
    _ = K*scale := by dsimp [K]; ring

/-- The manuscript's sharp dyadic prime-band estimates imply the exact
exceptional-set bound using the actual root and plane sums. -/
theorem exceptional_of_prime_band_estimates
    {A : ℝ} (hA : 0 ≤ A)
    (fiberEstimate : ∀ (P : Bivariate), 0 < yDegree P →
      Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
      ∀ (x : ℝ), 3 ≤ x → ∀ (t : ℤ), t ∉ discardSet P →
        ((specializationFactors P t).card : ℝ) * x -
          A * (P.totalDegree : ℝ)^2 *
            (complexity P + Real.log (2*x) + Real.log (2+|(t:ℝ)|)) *
            (Real.sqrt x * Real.log (2*x) + (P.totalDegree : ℝ)) ≤
          fiberBandRootSum (primitiveFiber P) t x)
    (curveEstimate : ∀ (P : Bivariate), 0 < yDegree P →
      Irreducible (genericFiber P) → BoundedGRH P.totalDegree →
      ∀ (x : ℝ), 3 ≤ x →
        planeBandSum (primitiveFiber P) x ≤ x +
          A * (P.totalDegree : ℝ)^2 * (complexity P + Real.log (2*x)) *
            (Real.sqrt x * Real.log (2*x) + (P.totalDegree : ℝ))) :
    ExceptionalStatement := by
  apply exceptional_of_weighted_prime_band_estimates fiberBandRootSum planeBandSum
    _ (fun P T x hT => summable_sinc_fiberBandRootSum P x T hT)
    (fun P T x hT hx hTx => fiberBandRootSum_sinc P T hT x hx hTx) hA fiberEstimate curveEstimate
  intro P t x
  unfold fiberBandRootSum
  apply Finset.sum_nonneg
  intro p _
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by exact_mod_cast (dyadicPrimes_prime p.property).one_le))

end Hilbert326.Revised
