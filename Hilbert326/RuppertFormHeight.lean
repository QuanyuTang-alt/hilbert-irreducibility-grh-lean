module

public import Hilbert326.RuppertForms
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! An effective bound on the value of a Ruppert minor in terms of the
maximum coefficient norm. -/

public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial

private theorem norm_coeff_mul_monomial_le
    (F : MvPolynomial (Fin 2) ℂ) (H : ℝ) (hF : ∀ m, ‖F.coeff m‖ ≤ H)
    (s m : Fin 2 →₀ ℕ) (a : ℂ) (hH : 0 ≤ H) :
    ‖(F * monomial s a).coeff m‖ ≤ H * ‖a‖ := by
  rw [coeff_mul_monomial']
  split_ifs
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hF _) (norm_nonneg _)
  · simpa only [norm_zero] using mul_nonneg hH (norm_nonneg a)

private theorem norm_coeff_pderiv_le
    (F : MvPolynomial (Fin 2) ℂ) (d : ℕ) (hD : F.totalDegree ≤ d)
    (H : ℝ) (hH : 0 ≤ H) (hF : ∀ m, ‖F.coeff m‖ ≤ H) (i : Fin 2) (m : Fin 2 →₀ ℕ) :
    ‖(pderiv i F).coeff m‖ ≤ H * d := by
  rw [coeff_pderiv]
  by_cases hz : F.coeff (m + Finsupp.single i 1) = 0
  · simpa [hz] using mul_nonneg hH (Nat.cast_nonneg (α := ℝ) d)
  have hmem := mem_support_iff.mpr hz
  have hdeg := (le_degreeOf_of_mem_support i hmem).trans ((degreeOf_le_totalDegree F i).trans hD)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hdeg
  rw [show (m i : ℂ) + 1 = ((m i + 1 : ℕ) : ℂ) by push_cast; rfl,
    norm_mul, Complex.norm_natCast]
  exact mul_le_mul (hF _) (by exact_mod_cast hdeg) (Nat.cast_nonneg _) hH

private theorem norm_coeff_ruppert_left_le
    (F : MvPolynomial (Fin 2) ℂ) (d : ℕ) (hd : F.totalDegree ≤ d)
    (H : ℝ) (hH : 0 ≤ H) (hF : ∀ m, ‖F.coeff m‖ ≤ H)
    (i j : Fin 2) (s m : Fin 2 →₀ ℕ) (hs : s j ≤ d) :
    ‖(ruppertEquation i j F (monomial s 1) 0).coeff m‖ ≤ 2*d*H := by
  simp only [ruppertEquation, map_zero, sub_zero, mul_zero, add_zero, MvPolynomial.coeff_sub, pderiv_monomial,
    one_mul]
  have h1 := norm_coeff_mul_monomial_le F H hF (s-Finsupp.single j 1) m (s j : ℂ) hH
  rw [Complex.norm_natCast] at h1
  have h2 := norm_coeff_mul_monomial_le (pderiv j F) (H*d)
    (norm_coeff_pderiv_le F d hd H hH hF j) s m 1 (by positivity)
  rw [norm_one, mul_one] at h2
  apply (norm_sub_le ..).trans
  have hs' : (s j : ℝ) ≤ d := by exact_mod_cast hs
  nlinarith only [h1, h2, mul_le_mul_of_nonneg_left hs' hH]

theorem norm_ruppertMatrix_entry_le
    (F : MvPolynomial (Fin 2) ℂ) (d : ℕ) (hd : F.totalDegree ≤ d)
    (H : ℝ) (hH : 0 ≤ H) (hF : ∀ m, ‖F.coeff m‖ ≤ H)
    (r : RuppertMonomial (d+(d-1))) (c : RuppertMonomial (d-1) ⊕ RuppertMonomial (d-1)) :
    ‖ruppertMatrix d F hd r c‖ ≤ 2*d*H := by
  have hco (c : RuppertMonomial (d-1)) (j : Fin 2) : c.val j ≤ d :=
    (ruppertMonomial_coordinate_le c j).trans (Nat.sub_le ..)
  cases c with
  | inl c =>
    rw [ruppertMatrix_inl]
    exact norm_coeff_ruppert_left_le F d hd H hH hF 0 1 c.val r.val (hco c 1)
  | inr c =>
    rw [ruppertMatrix_inr, ruppertEquation_swap 1 0 F (monomial c.val 1) 0, MvPolynomial.coeff_neg, norm_neg]
    exact norm_coeff_ruppert_left_le F d hd H hH hF 1 0 c.val r.val (hco c 0)

private theorem norm_det_le_factorial (r : ℕ) (A : Matrix (Fin r) (Fin r) ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hA : ∀ i j, ‖A i j‖ ≤ B) :
    ‖A.det‖ ≤ (r.factorial : ℝ) * B^r := by
  classical
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin r), B^r := by
      apply Finset.sum_le_sum
      intro π _
      have hp : ‖∏ i, A (π i) i‖ ≤ B^r := by
        rw [norm_prod]
        calc
          _ ≤ ∏ _i : Fin r, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hA _ _)
          _ = B^r := by simp
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
      · simpa only [h, one_smul] using hp
      · simpa [h, Units.smul_def] using hp
    _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]

/-- The value of the integral form is bounded by one coefficient times a
Leibniz expansion of the selected minor. -/
theorem IntegralRuppertCertificate.norm_eval_le {d : ℕ} (b : IntegralRuppertCertificate d)
    (F : MvPolynomial (Fin 2) ℂ) (hd : F.totalDegree ≤ d)
    (H : ℝ) (hH : 0 ≤ H) (hF : ∀ m, ‖F.coeff m‖ ≤ H) :
    ‖b.form.eval₂ (Int.castRingHom ℂ) (fun s => F.coeff s.val)‖ ≤
      H * ((ruppertMinorSize d).factorial : ℝ) * (2*d*H)^(ruppertMinorSize d) := by
  rw [IntegralRuppertCertificate.form, integralRuppertForm_eval _ _ _ _ _ _ hd, norm_mul, mul_assoc]
  exact mul_le_mul (hF _) (norm_det_le_factorial _ _ _ (by positivity)
    (fun i j => norm_ruppertMatrix_entry_le F d hd H hH hF (b.row i) (b.col j)))
    (norm_nonneg _) hH

/-- A bound convenient for the coefficient-field norm in the manuscript.
The dependence on the degree is quadratic in the logarithm. -/
theorem IntegralRuppertCertificate.norm_eval_le_exp {d : ℕ} (b : IntegralRuppertCertificate d)
    (F : MvPolynomial (Fin 2) ℂ) (hF : F.totalDegree ≤ d) (hd : 0 < d)
    (M : ℝ) (hM : 1 ≤ M) (hdM : (d : ℝ) ≤ M)
    (hc : ∀ m, ‖F.coeff m‖ ≤ Real.exp (6*M)) :
    ‖b.form.eval₂ (Int.castRingHom ℂ) (fun s => F.coeff s.val)‖ ≤
      Real.exp (30*(d : ℝ)^2*M) := by
  let H := Real.exp (6*M)
  let r := ruppertMinorSize d
  have hr : r ≤ 2*d^2 := by
    unfold r ruppertMinorSize
    have h := ruppertMonomial_card_le (d-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h
    omega
  have hrR : (r : ℝ) ≤ 2*(d : ℝ)^2 := by exact_mod_cast hr
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hDR : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hM0 : 0 ≤ M := by linarith
  have hH : 0 ≤ H := (Real.exp_pos _).le
  have h2 : (d : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp M]
  have h4 : (4 : ℝ) ≤ Real.exp (3*M) := by linarith [Real.add_one_le_exp (3*M)]
  have hbase : (r : ℝ)*(2*d*H) ≤ Real.exp (12*M) := calc
    _ ≤ 2*(d : ℝ)^2*(2*d*H) := mul_le_mul_of_nonneg_right hrR (by positivity)
    _ = 4*(d : ℝ)^3*H := by ring
    _ ≤ Real.exp (3*M) * (Real.exp M)^3 * H := by
      gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, show H = Real.exp (6*M) from rfl, ← Real.exp_add]
      congr 1
      push_cast
      ring
  have hf : (r.factorial : ℝ) ≤ (r : ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (r:ℝ)*(2*d*H)) hbase r
  have hExp : 6*M + (r : ℝ)*(12*M) ≤ 30*(d : ℝ)^2*M := by
    have hDsq : 1 ≤ (d:ℝ)^2 := by nlinarith [mul_nonneg hDR (sub_nonneg.mpr hD)]
    nlinarith only [mul_le_mul_of_nonneg_right hrR hM0,
      mul_le_mul_of_nonneg_right hDsq hM0]
  calc
    _ ≤ H * (r.factorial : ℝ) * (2*d*H)^r := b.norm_eval_le F hF H hH hc
    _ ≤ H * (r : ℝ)^r * (2*d*H)^r := by gcongr
    _ = H * ((r : ℝ)*(2*d*H))^r := by rw [mul_pow]; ring
    _ ≤ H * (Real.exp (12*M))^r := mul_le_mul_of_nonneg_left hpow hH
    _ = Real.exp (6*M + (r : ℝ)*(12*M)) := by rw [← Real.exp_nat_mul, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr hExp

end Hilbert326.Revised
