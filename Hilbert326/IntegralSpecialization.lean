module

public import Hilbert326.DiscardSet
public import Hilbert326.GoodReduction
public import Hilbert326.FiberDiscriminant
public import Hilbert326.SpecializationHeight

/-! The actual integral specialization feeds the binary-form bad-prime integer. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

/-- Specialize the parameter in the integral coefficient ring before reducing or casting. -/
def specializeInt (P : Bivariate) (t : ℤ) : ℤ[X] :=
  (asY P).map (evalRingHom t)

/-- Integral and rational specialization are compatible. -/
theorem specializeInt_map_rat (P : Bivariate) (t : ℤ) :
    (specializeInt P t).map (Int.castRingHom ℚ) = specialize P t := by
  ext i
  simp only [specializeInt, specialize, coeff_map, coe_evalRingHom, coe_eval₂RingHom]
  exact (eval₂_at_apply (Int.castRingHom ℚ) t).symm

/-- Off the actual discard set the integral fiber has the expected degree and a
nonzero polynomial whose prime divisors are the bad primes for reduction. -/
theorem specializeInt_off_discardSet (P : Bivariate) (hi : Irreducible (genericFiber P))
    (hy : 0 < yDegree P) (t : ℤ) (ht : t ∉ discardSet P) :
    let f := specializeInt (primitiveFiber P) t
    f.natDegree = yDegree P ∧ f.leadingCoeff * f.discr ≠ 0 := by
  let f := specializeInt (primitiveFiber P) t
  change f.natDegree = yDegree P ∧ f.leadingCoeff * f.discr ≠ 0
  have hm : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective f
  have ⟨_, hd, hs⟩ := specialize_off_discardSet P hi t ht
  rw [specializeInt_map_rat] at hm
  have hf := hm.symm.trans hd
  refine ⟨hf, leadingCoeff_mul_discr_ne_zero f (hf ▸ hy) ?_⟩
  rwa [specializeInt_map_rat]

/-- Maximum absolute coefficient of the integral specialization. -/
def intPolynomialHeight (f : ℤ[X]) : ℕ := f.support.sup fun i => (f.coeff i).natAbs

/-- An effective bound for the bad-prime integer of the actual specialized primitive
part, with quadratic dependence on the original total degree. -/
theorem specializeInt_discr_budget (P : Bivariate) (hi : Irreducible (genericFiber P))
    (hy : 0 < yDegree P) (t : ℤ) (ht : t ∉ discardSet P) :
    let f := specializeInt (primitiveFiber P) t
    Real.log |((f.leadingCoeff * f.discr : ℤ) : ℝ)| ≤
      20 * (P.totalDegree : ℝ)^2 * (complexity P + Real.log (2+|(t : ℝ)|)) := by
  classical
  let F := primitiveFiber P
  let f := specializeInt F t
  let d := P.totalDegree
  let n := f.natDegree
  let M := complexity P
  let L := Real.log (2+|(t : ℝ)|)
  let H := intPolynomialHeight f
  change Real.log |((f.leadingCoeff * f.discr : ℤ) : ℝ)| ≤ 20 * (d : ℝ)^2 * (M + L)
  obtain ⟨hd, hz⟩ := specializeInt_off_discardSet P hi hy t ht
  have hn : 0 < n := by
    change 0 < (specializeInt (primitiveFiber P) t).natDegree
    rwa [hd]
  have hf : f ≠ 0 := by intro h; simp [n, h] at hn
  have hP : asY P ≠ 0 := by
    intro h; exact hi.ne_zero (by simp [genericFiber, h])
  have hP' : P ≠ 0 := by intro h; exact hP (by simp [asY,h])
  have hF : F ≠ 0 := by intro h; apply hf; simp [f, h, specializeInt, asY]
  have hdeg := primitiveFiber_totalDegree_le P hP
  have hnd : n ≤ d := by
    rw [show n = yDegree P from hd, ← yDegree_primitiveFiber P]
    have hrow := (totalDegree_le_iff_row F d).mp hdeg (asY F).natDegree
      (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr (by
        rw [asY_primitiveFiber]; exact (asY P).primPart_ne_zero))
    exact (Nat.le_add_right _ _).trans hrow
  have hLn : 0 ≤ L := Real.log_nonneg (by linarith [abs_nonneg (t : ℝ)])
  have hH (i : ℕ) : |f.coeff i| ≤ (H : ℤ) := by
    rw [Int.abs_eq_natAbs]
    by_cases h : f.coeff i = 0
    · simp [h]
    · exact_mod_cast (Finset.le_sup (s := f.support) (f := fun j => (f.coeff j).natAbs)
        (mem_support_iff.mpr h) : (f.coeff i).natAbs ≤ H)
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup f.support
    (Polynomial.support_nonempty.mpr hf) (fun i => (f.coeff i).natAbs)
  change H = (f.coeff j).natAbs at he
  have hj' := mem_support_iff.mp hj
  have hH1 : (1 : ℤ) ≤ H := by
    rw [he]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by simpa using hj')
  have hHlog : Real.log (H : ℝ) ≤ complexity F + (F.totalDegree : ℝ)*L := by
    have hr := specializeInt_map_rat F t
    have hc := congrArg (fun p : ℚ[X] => p.coeff j) hr
    simp only [coeff_map] at hc
    have hne : (specialize F t).coeff j ≠ 0 := by
      rw [← hc]
      intro h
      apply hj'
      change (f.coeff j : ℚ) = 0 at h
      exact_mod_cast h
    have hh := specialize_log_coeff_le F t j hF hne
    rw [← hc] at hh
    change Real.log ‖(((f.coeff j : ℤ) : ℚ) : ℂ)‖ ≤ _ at hh
    rw [Rat.cast_intCast, Complex.norm_intCast] at hh
    rw [he]
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    exact hh
  have hdM : (d : ℝ) + 2 ≤ M := by
    have hH0 : (1:ℝ) ≤ height P := by exact_mod_cast height_pos P hP'
    unfold M complexity
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 * height P by linarith)]
  have hFM : complexity F ≤ 3*M := by
    unfold complexity
    change 2 + (F.totalDegree : ℝ) + Real.log (2*(height F : ℝ)) ≤ 3*M
    linarith [primitiveFiber_logHeight_le P hP, (show (F.totalDegree : ℝ) ≤ d by exact_mod_cast hdeg)]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hH1R : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hndR : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have hlogn : Real.log (2*(n:ℝ)) ≤ 2*M := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2*n by positivity)
    linarith
  have hL' : (F.totalDegree : ℝ)*L ≤ (d:ℝ)*L :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg) hLn
  have hlog : Real.log (2*(n:ℝ)*H) ≤ 5*M + (d:ℝ)*L := by
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith
  have hM : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hd1 : (1 : ℝ) ≤ d := hn1.trans hndR
  calc
    _ ≤ 4 * (n : ℝ) * Real.log (2*(n:ℝ)*H) := log_leadingCoeff_mul_discr_le f H hH1 hn hH hz
    _ ≤ 4 * (n : ℝ) * (5*M + (d:ℝ)*L) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 4 * (d : ℝ) * (5*M + (d:ℝ)*L) := by gcongr
    _ ≤ _ := by
      have hd2 : (d : ℝ) ≤ (d:ℝ)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hd2 hM, mul_nonneg (sq_nonneg (d:ℝ)) hLn]

/-- The actual field discriminants and the actual exceptional prime set share
the same budget for a specialization outside the discard set. -/
theorem specializeInt_field_and_prime_budget (P : Bivariate) (hi : Irreducible (genericFiber P))
    (hy : 0 < yDegree P) (t : ℤ) (ht : t ∉ discardSet P) :
    let f := specializeInt (primitiveFiber P) t
    ∃ hf : f ≠ 0,
      (∑ᶠ I : MaximalSpectrum (fiberAlgebra f), Real.log |(fiberFieldDiscr f hf I : ℝ)|) ≤
        20 * (P.totalDegree : ℝ)^2 * (complexity P + Real.log (2+|(t : ℝ)|)) ∧
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ (p : ℤ) ∣ f.leadingCoeff * f.discr) →
        (∑ p ∈ S, Real.log (p : ℝ)) ≤
          20 * (P.totalDegree : ℝ)^2 * (complexity P + Real.log (2+|(t : ℝ)|)) := by
  let f := specializeInt (primitiveFiber P) t
  obtain ⟨hd, hz⟩ := specializeInt_off_discardSet P hi hy t ht
  change f.natDegree = yDegree P at hd
  change f.leadingCoeff * f.discr ≠ 0 at hz
  have hn : 0 < f.natDegree := hd.symm ▸ hy
  have hf : f ≠ 0 := fun h => hz (by simp [h])
  have hsep : (f.map (Int.castRingHom ℚ)).Separable := by
    rw [specializeInt_map_rat]
    exact (specialize_off_discardSet P hi t ht).2.2
  have hbudget := specializeInt_discr_budget P hi hy t ht
  refine ⟨hf, (fiber_log_discr_le f hf hn hsep).trans (?_ : _ ≤ _), ?_⟩
  · have hdiv : f.discr ∣ f.leadingCoeff * f.discr := dvd_mul_left _ _
    have hle : f.discr.natAbs ≤ (f.leadingCoeff * f.discr).natAbs :=
      Int.natAbs_le_of_dvd_ne_zero hdiv hz
    have hleR : |(f.discr : ℝ)| ≤ |((f.leadingCoeff * f.discr : ℤ) : ℝ)| := by
      exact_mod_cast (show |f.discr| ≤ |f.leadingCoeff * f.discr| by
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]; exact_mod_cast hle)
    have hpos : 0 < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast (right_ne_zero_of_mul hz))
    exact (Real.log_le_log hpos hleR).trans hbudget
  · intro S hS
    refine (badPrimeLogWeight (f.leadingCoeff * f.discr) hz S hS).trans ?_
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
    exact hbudget

end Hilbert326.Revised
