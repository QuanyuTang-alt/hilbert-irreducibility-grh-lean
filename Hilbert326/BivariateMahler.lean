module

public import Hilbert326.Statement

/-! Iterated logarithmic Mahler measure for actual complex bivariate
polynomials. The outer integrations are proved integrable; no integrability
premise is inserted into a coefficient-height theorem. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial MeasureTheory Filter Real
open scoped Topology

/-- Evaluate the inner variable on the unit circle, leaving the outer variable. -/
def circleFiber (p : ℂ[X][X]) (θ : ℝ) : ℂ[X] :=
  p.map (Polynomial.evalRingHom (circleMap 0 1 θ))

/-- The actual inner logarithmic Mahler measure as a function of the other angle. -/
def fiberLogMahler (p : ℂ[X][X]) (θ : ℝ) : ℝ := (circleFiber p θ).logMahlerMeasure

/-- Sum of the absolute values of every coefficient, without flattening the ring. -/
def bivariateCoeffSum (p : ℂ[X][X]) : ℝ :=
  p.sum (fun _ q => q.sum (fun _ c => ‖c‖))

/-- The iterated logarithmic Mahler measure. -/
def bivariateLogMahler (p : ℂ[X][X]) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, fiberLogMahler p θ

/-- A nonzero univariate polynomial vanishes at only finitely many circle
angles in a single period. -/
theorem circle_eval_ne_zero_ae (p : ℂ[X]) (hp : p ≠ 0) :
    ∀ᵐ θ ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)),
      p.eval (circleMap 0 1 θ) ≠ 0 := by
  rw [ae_restrict_iff' measurableSet_uIoc]
  refine Set.Finite.measure_zero ?_ _
  simp only [ne_eq, Set.compl_setOf, Classical.not_imp, Decidable.not_not]
  refine Set.Finite.of_finite_image (f := circleMap 0 1) (p.roots.finite_toSet.subset ?_) ?_
  · rintro z ⟨θ, ⟨_, heval⟩, rfl⟩
    exact (Polynomial.mem_roots hp).mpr heval
  · grw [Set.setOf_and, Set.inter_subset_left]
    exact injOn_circleMap_of_abs_sub_le one_ne_zero (by simp)

/-- Joint evaluation of a bivariate polynomial is continuous, proved by its
actual polynomial operations. -/
theorem bivariate_eval_continuous (p : ℂ[X][X]) :
    Continuous (fun zw : ℂ × ℂ => (p.map (Polynomial.evalRingHom zw.2)).eval zw.1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial n q =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial]
    exact (q.continuous.comp continuous_snd).mul (continuous_fst.pow n)

/-- The fiber Mahler measure is measurable even where a fiber vanishes. -/
theorem fiberLogMahler_stronglyMeasurable (p : ℂ[X][X]) :
    StronglyMeasurable (fiberLogMahler p) := by
  have hc : Continuous (fun t : ℝ × ℝ =>
      (circleFiber p t.1).eval (circleMap 0 1 t.2)) := by
    change Continuous (fun t : ℝ × ℝ =>
      (p.map (Polynomial.evalRingHom (circleMap 0 1 t.1))).eval (circleMap 0 1 t.2))
    exact (bivariate_eval_continuous p).comp
      ((by fun_prop : Continuous (fun t : ℝ × ℝ => circleMap 0 1 t.2)).prodMk
        (by fun_prop : Continuous (fun t : ℝ × ℝ => circleMap 0 1 t.1)))
  have hm : StronglyMeasurable (fun t : ℝ × ℝ =>
      Real.log ‖(circleFiber p t.1).eval (circleMap 0 1 t.2)‖) := by
    exact (Real.measurable_log.comp hc.norm.measurable).stronglyMeasurable
  have hi := hm.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 (2 * Real.pi)))
  have he : fiberLogMahler p = fun θ => (2 * Real.pi)⁻¹ *
      ∫ φ, Real.log ‖(circleFiber p θ).eval (circleMap 0 1 φ)‖
        ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)) := by
    funext θ
    simp only [fiberLogMahler, Polynomial.logMahlerMeasure, Real.circleAverage_def,
      smul_eq_mul, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [he]
  exact hi.const_mul _

/-- Evaluation on the unit circle is bounded by the actual coefficient l1 norm. -/
theorem circle_eval_norm_le_coeffSum (p : ℂ[X]) (θ : ℝ) :
    ‖p.eval (circleMap 0 1 θ)‖ ≤ p.sum (fun _ c => ‖c‖) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply norm_sum_le_of_le
  intro i hi
  simp [norm_mul, norm_pow]

/-- The l1 norm of any circle fiber is bounded by the actual bivariate l1 norm. -/
theorem circleFiber_coeffSum_le (p : ℂ[X][X]) (θ : ℝ) :
    (circleFiber p θ).sum (fun _ c => ‖c‖) ≤ bivariateCoeffSum p := by
  classical
  rw [Polynomial.sum_def, bivariateCoeffSum, Polynomial.sum_def]
  calc
    _ ≤ ∑ i ∈ p.support, ‖(circleFiber p θ).coeff i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Polynomial.support_map_subset _ p) (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ i ∈ p.support, (p.coeff i).sum (fun _ c => ‖c‖) := by
      apply Finset.sum_le_sum
      intro i hi
      change ‖((p.map (Polynomial.evalRingHom (circleMap 0 1 θ))).coeff i)‖ ≤ _
      rw [Polynomial.coeff_map]
      exact circle_eval_norm_le_coeffSum (p.coeff i) θ

/-- A nonzero bivariate polynomial has strictly positive coefficient l1 norm. -/
theorem bivariateCoeffSum_pos (p : ℂ[X][X]) (hp : p ≠ 0) : 0 < bivariateCoeffSum p := by
  classical
  rw [bivariateCoeffSum, Polynomial.sum_def]
  apply Finset.sum_pos'
  · intro i hi
    rw [Polynomial.sum_def]
    exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  · refine ⟨p.natDegree, Polynomial.natDegree_mem_support_of_nonzero hp, ?_⟩
    have hq : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    rw [Polynomial.sum_def]
    apply Finset.sum_pos'
    · exact fun _ _ => norm_nonneg _
    · exact ⟨(p.coeff p.natDegree).natDegree,
        Polynomial.natDegree_mem_support_of_nonzero hq,
        norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)⟩

/-- The nonzero leading coefficient survives almost every circle parameter. -/
theorem circleFiber_leading_ae (p : ℂ[X][X]) (hp : p ≠ 0) :
    ∀ᵐ θ ∂volume.restrict (Set.uIoc 0 (2 * Real.pi)),
      (circleFiber p θ).leadingCoeff = p.leadingCoeff.eval (circleMap 0 1 θ) ∧
        circleFiber p θ ≠ 0 := by
  have hq := Polynomial.leadingCoeff_ne_zero.mpr hp
  filter_upwards [circle_eval_ne_zero_ae p.leadingCoeff hq] with θ hθ
  have hl := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero
    (Polynomial.evalRingHom (circleMap 0 1 θ)) hθ
  refine ⟨hl, ?_⟩
  exact Polynomial.leadingCoeff_ne_zero.mp (hl ▸ hθ)

/-- The actual inner Mahler measure is bounded below by its leading row. -/
theorem fiberLogMahler_lower_ae (p : ℂ[X][X]) (hp : p ≠ 0) :
    (fun θ => Real.log ‖p.leadingCoeff.eval (circleMap 0 1 θ)‖) ≤ᵐ[
      volume.restrict (Set.uIoc 0 (2 * Real.pi))] fiberLogMahler p := by
  filter_upwards [circleFiber_leading_ae p hp] with θ hθ
  rw [fiberLogMahler, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, ← hθ.1]
  exact Real.log_le_log (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hθ.2))
    (Polynomial.leadingCoeff_le_mahlerMeasure _)

/-- The actual inner Mahler measure has a uniform logarithmic upper bound. -/
theorem fiberLogMahler_upper_ae (p : ℂ[X][X]) (hp : p ≠ 0) :
    fiberLogMahler p ≤ᵐ[volume.restrict (Set.uIoc 0 (2 * Real.pi))]
      (fun _ => Real.log (bivariateCoeffSum p)) := by
  filter_upwards [circleFiber_leading_ae p hp] with θ hθ
  rw [fiberLogMahler, Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
  exact Real.log_le_log (Polynomial.mahlerMeasure_pos_of_ne_zero hθ.2)
    ((Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans (circleFiber_coeffSum_le p θ))

/-- The outer logarithmic Mahler integral is genuinely integrable for every
bivariate polynomial, including those with finitely many zero fibers. -/
theorem fiberLogMahler_intervalIntegrable (p : ℂ[X][X]) :
    IntervalIntegrable (fiberLogMahler p) volume 0 (2 * Real.pi) := by
  by_cases hp : p = 0
  · subst p
    have he : fiberLogMahler (0 : ℂ[X][X]) = fun _ => 0 := by
      funext θ
      simp [fiberLogMahler, circleFiber]
    rw [he]
    exact intervalIntegrable_const
  · rw [intervalIntegrable_iff]
    exact integrable_of_le_of_le (fiberLogMahler_stronglyMeasurable p).aestronglyMeasurable
      (fiberLogMahler_lower_ae p hp) (fiberLogMahler_upper_ae p hp)
      p.leadingCoeff.intervalIntegrable_mahlerMeasure.def' (by
        rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        exact integrable_const _)

/-- Successive Jensen lower bounds give the actual leading-row Mahler bound. -/
theorem leadingRow_logMahler_le (p : ℂ[X][X]) (hp : p ≠ 0) :
    p.leadingCoeff.logMahlerMeasure ≤ bivariateLogMahler p := by
  rw [Polynomial.logMahlerMeasure, Real.circleAverage_def, smul_eq_mul, bivariateLogMahler]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  apply setIntegral_mono_ae_restrict p.leadingCoeff.intervalIntegrable_mahlerMeasure.1
    (fiberLogMahler_intervalIntegrable p).1
  simpa only [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using fiberLogMahler_lower_ae p hp

/-- Multiplicativity of the actual inner fibers. -/
theorem circleFiber_mul (p q : ℂ[X][X]) (θ : ℝ) :
    circleFiber (p * q) θ = circleFiber p θ * circleFiber q θ := by
  exact Polynomial.map_mul (Polynomial.evalRingHom (circleMap 0 1 θ))

/-- The genuinely integrable iterated logarithmic measure is additive on
products of nonzero bivariate polynomials. -/
theorem bivariateLogMahler_mul (p q : ℂ[X][X]) (hp : p ≠ 0) (hq : q ≠ 0) :
    bivariateLogMahler (p*q) = bivariateLogMahler p + bivariateLogMahler q := by
  unfold bivariateLogMahler
  rw [← mul_add, ← intervalIntegral.integral_add
    (fiberLogMahler_intervalIntegrable p) (fiberLogMahler_intervalIntegrable q)]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [circleFiber_leading_ae p hp, circleFiber_leading_ae q hq] with θ hpθ hqθ
  rw [fiberLogMahler, fiberLogMahler, fiberLogMahler, circleFiber_mul]
  exact Polynomial.logMahlerMeasure_mul_eq_add_logMahlerMeasure
    (mul_ne_zero hpθ.2 hqθ.2)

/-- A genuine upper bound by the bivariate coefficient l1 norm. -/
theorem bivariateLogMahler_le_log_coeffSum (p : ℂ[X][X]) (hp : p ≠ 0) :
    bivariateLogMahler p ≤ Real.log (bivariateCoeffSum p) := by
  have he : Real.log (bivariateCoeffSum p) = (2 * Real.pi)⁻¹ *
      ∫ _θ in (0 : ℝ)..2 * Real.pi, Real.log (bivariateCoeffSum p) := by simp; field_simp
  rw [bivariateLogMahler, he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  apply setIntegral_mono_ae_restrict (fiberLogMahler_intervalIntegrable p).1 (by exact integrable_const _)
  simpa only [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using fiberLogMahler_upper_ae p hp

/-- The logarithm of the nested leading coefficient is bounded by the actual
iterated measure, by two successive one-variable Jensen inequalities. -/
theorem nestedLeading_log_le (p : ℂ[X][X]) (hp : p ≠ 0) :
    Real.log ‖p.leadingCoeff.leadingCoeff‖ ≤ bivariateLogMahler p := by
  exact (Real.log_le_log
    (norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)))
    (Polynomial.leadingCoeff_le_mahlerMeasure p.leadingCoeff)).trans
    (by rw [← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]; exact leadingRow_logMahler_le p hp)

/-- A normalized nested leading coefficient gives nonnegative iterated measure. -/
theorem bivariateLogMahler_nonneg_of_nestedLeading_one (p : ℂ[X][X])
    (hp : p.leadingCoeff.leadingCoeff = 1) : 0 ≤ bivariateLogMahler p := by
  have hp0 : p ≠ 0 := by intro hz; simp [hz] at hp
  simpa only [hp, norm_one, Real.log_one] using nestedLeading_log_le p hp0

/-- The logarithm of any nonzero row is bounded almost everywhere by the
fiber measure plus the sharp linear outer-degree loss. -/
theorem row_log_le_fiberLogMahler_ae (p : ℂ[X][X]) (i : ℕ) (hi : p.coeff i ≠ 0) :
    (fun θ => Real.log ‖(p.coeff i).eval (circleMap 0 1 θ)‖) ≤ᵐ[
      volume.restrict (Set.uIoc 0 (2 * Real.pi))]
      (fun θ => fiberLogMahler p θ + (p.natDegree : ℝ) * Real.log 2) := by
  have hp : p ≠ 0 := by intro hz; simp [hz] at hi
  filter_upwards [circleFiber_leading_ae p hp, circle_eval_ne_zero_ae (p.coeff i) hi] with θ hpθ hiθ
  have hc := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure i (circleFiber p θ)
  have hn : (circleFiber p θ).natDegree ≤ p.natDegree := Polynomial.natDegree_map_le
  have hb : ((circleFiber p θ).natDegree.choose i : ℝ) ≤ (2 : ℝ)^p.natDegree := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hnorm : ‖(p.coeff i).eval (circleMap 0 1 θ)‖ ≤ (2 : ℝ)^p.natDegree *
      (circleFiber p θ).mahlerMeasure := by
    change ‖((p.map (Polynomial.evalRingHom (circleMap 0 1 θ))).coeff i)‖ ≤ _ at hc
    rw [Polynomial.coeff_map] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right hb (Polynomial.mahlerMeasure_nonneg _))
  have hlog := Real.log_le_log (norm_pos_iff.mpr hiθ) hnorm
  rw [Real.log_mul (by positivity) (Polynomial.mahlerMeasure_pos_of_ne_zero hpθ.2).ne',
    Real.log_pow, ← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure] at hlog
  exact hlog.trans_eq (add_comm _ _)

/-- Integrating the actual row inequality proves the first step of the
bivariate coefficient bound; integrability is supplied by proved theorems. -/
theorem row_logMahler_le (p : ℂ[X][X]) (i : ℕ) (hi : p.coeff i ≠ 0) :
    (p.coeff i).logMahlerMeasure ≤ bivariateLogMahler p + (p.natDegree : ℝ) * Real.log 2 := by
  have hineq : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      Real.log ‖(p.coeff i).eval (circleMap 0 1 θ)‖ ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
        (fiberLogMahler p θ + (p.natDegree : ℝ) * Real.log 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    apply setIntegral_mono_ae_restrict (p.coeff i).intervalIntegrable_mahlerMeasure.1
      ((fiberLogMahler_intervalIntegrable p).add intervalIntegrable_const).1
    simpa only [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] using
      row_log_le_fiberLogMahler_ae p i hi
  rw [intervalIntegral.integral_add (fiberLogMahler_intervalIntegrable p) intervalIntegrable_const,
    mul_add, intervalIntegral.integral_const] at hineq
  have he : (2*Real.pi)⁻¹ * ((2*Real.pi - 0) • ((p.natDegree : ℝ)*Real.log 2)) =
      (p.natDegree : ℝ)*Real.log 2 := by simp [smul_eq_mul, ← mul_assoc]
  rw [he] at hineq
  exact hineq

/-- A true coefficient-height bound, with a linear degree exponent and no
extra analytic premises. -/
theorem bivariate_coeff_norm_le (p : ℂ[X][X]) (i j : ℕ) :
    ‖(p.coeff i).coeff j‖ ≤ (2 : ℝ)^(p.natDegree + (p.coeff i).natDegree) *
      Real.exp (bivariateLogMahler p) := by
  by_cases hi : p.coeff i = 0
  · simp only [hi, Polynomial.coeff_zero, norm_zero]
    positivity
  have hc := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure j (p.coeff i)
  have hchoose : ((p.coeff i).natDegree.choose j : ℝ) ≤ (2 : ℝ)^(p.coeff i).natDegree := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have hM : (p.coeff i).mahlerMeasure ≤ Real.exp (bivariateLogMahler p) * (2 : ℝ)^p.natDegree := by
    have H := Real.exp_le_exp.mpr (row_logMahler_le p i hi)
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      Real.exp_log (Polynomial.mahlerMeasure_pos_of_ne_zero hi), Real.exp_add,
      ← Real.log_pow, Real.exp_log (by positivity)] at H
    exact H
  calc
    _ ≤ (2 : ℝ)^(p.coeff i).natDegree * (p.coeff i).mahlerMeasure :=
      hc.trans (mul_le_mul_of_nonneg_right hchoose (Polynomial.mahlerMeasure_nonneg _))
    _ ≤ (2 : ℝ)^(p.coeff i).natDegree * (Real.exp (bivariateLogMahler p) * (2 : ℝ)^p.natDegree) := by gcongr
    _ = _ := by rw [pow_add]; ring

/-- Constant multiplication changes the iterated logarithmic measure by
exactly the logarithm of the scalar norm. -/
theorem bivariateLogMahler_C_C_mul (a : ℂ) (p : ℂ[X][X]) (ha : a ≠ 0) (hp : p ≠ 0) :
    bivariateLogMahler (Polynomial.C (Polynomial.C a) * p) = Real.log ‖a‖ + bivariateLogMahler p := by
  rw [bivariateLogMahler_mul _ _ (by simpa using ha) hp]
  have he : bivariateLogMahler (Polynomial.C (Polynomial.C a)) = Real.log ‖a‖ := by
    simp [bivariateLogMahler, fiberLogMahler, circleFiber, smul_eq_mul, ← mul_assoc]
  rw [he]

/-- The actual finite product of nonzero factors has the sum of their measures. -/
theorem bivariateLogMahler_prod {ι : Type*} (S : Finset ι) (G : ι → ℂ[X][X])
    (hG : ∀ i ∈ S, G i ≠ 0) :
    bivariateLogMahler (∏ i ∈ S, G i) = ∑ i ∈ S, bivariateLogMahler (G i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bivariateLogMahler, fiberLogMahler, circleFiber]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      bivariateLogMahler_mul _ _ (hG i (Finset.mem_insert_self _ _))
        (Finset.prod_ne_zero_iff.mpr (fun j hj => hG j (Finset.mem_insert_of_mem hj))),
      ih (fun j hj => hG j (Finset.mem_insert_of_mem hj))]

end Hilbert326.Revised
