module

public import Hilbert326.RevisedProgression
public import Hilbert326.Specialization

/-! Total degree under the affine substitution in the progression corollary. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

/-- Coefficient compatibility between the two univariate indices and the bivariate exponent. -/
theorem coefficient_pair (P : Bivariate) (i j : ℕ) :
    ((asY P).coeff i).coeff j = P.coeff ((Finsupp.single (0 : Fin 1) j).cons i) := by
  unfold asY
  rw [Polynomial.coeff_map]
  change (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)
    ((MvPolynomial.finSuccEquiv ℤ 1 P).coeff i)).coeff j = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.finSuccEquiv_coeff_coeff]
  rfl

private theorem cons_one (i j : ℕ) : ((Finsupp.single (0 : Fin 1) j).cons i) 1 = j := by
  change ((Finsupp.single (0 : Fin 1) j).cons i) (Fin.succ (0 : Fin 1)) = j
  rw [Finsupp.cons_succ, Finsupp.single_eq_same]

private theorem coefficient_pair_index (s : Fin 2 →₀ ℕ) :
    (Finsupp.single (0 : Fin 1) (s 1)).cons (s 0) = s := by
  ext i
  fin_cases i
  · simp [Finsupp.cons_zero]
  · exact cons_one (s 0) (s 1)

private theorem totalDegree_le_iff_coeff (P : Bivariate) (d : ℕ) :
    P.totalDegree ≤ d ↔ ∀ i j, ((asY P).coeff i).coeff j ≠ 0 → i+j ≤ d := by
  constructor
  · intro h i j hj
    rw [coefficient_pair] at hj
    have H := (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hj)).trans h
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two, Finsupp.cons_zero, cons_one] using H
  · intro h
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro s hs
    have hn := MvPolynomial.mem_support_iff.1 hs
    have H := h (s 0) (s 1) (by rwa [coefficient_pair, coefficient_pair_index])
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using H

/-- Total degree in terms of the nonzero coefficients of the polynomial in Y. -/
theorem totalDegree_le_iff_row (P : Bivariate) (d : ℕ) :
    P.totalDegree ≤ d ↔ ∀ i, (asY P).coeff i ≠ 0 → i + ((asY P).coeff i).natDegree ≤ d := by
  rw [totalDegree_le_iff_coeff]
  constructor
  · intro h i hi
    apply h
    simpa only [Polynomial.coeff_natDegree, Polynomial.leadingCoeff_ne_zero] using hi
  · intro h i j hij
    have hi : (asY P).coeff i ≠ 0 := by intro H; rw [H, Polynomial.coeff_zero] at hij; exact hij rfl
    exact (Nat.add_le_add_left (Polynomial.le_natDegree_of_ne_zero hij) i).trans (h i hi)

private theorem linear_natDegree (m a : ℤ) (hm : m ≠ 0) :
    (C a + C m * (X : ℤ[X])).natDegree = 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_add_le_of_le (m := 1) (n := 1) ?_ ?_
    · simp
    · exact (natDegree_mul_le).trans (by simp)
  · rw [coeff_add, coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
    simpa using hm

/-- Composition with a nonconstant affine polynomial in X preserves total degree. -/
theorem totalDegree_affine (P : Bivariate) (m a : ℤ) (hm : m ≠ 0) :
    (affine P m a).totalDegree = P.totalDegree := by
  have hrows (i : ℕ) : (asY (affine P m a)).coeff i =
      ((asY P).coeff i).comp (C a + C m * X) := by
    rw [asY_affine, Polynomial.coeff_map]
    rfl
  have hdeg (i : ℕ) : ((asY (affine P m a)).coeff i).natDegree = ((asY P).coeff i).natDegree := by
    rw [hrows, natDegree_comp, linear_natDegree m a hm, mul_one]
  have hz (i : ℕ) : (asY (affine P m a)).coeff i = 0 ↔ (asY P).coeff i = 0 := by
    constructor
    · intro h
      have h1 := hdeg i
      rw [h, natDegree_zero] at h1
      have hc := eq_C_of_natDegree_eq_zero h1.symm
      rw [hrows, hc, C_comp, C_eq_zero] at h
      rw [hc, h, C_0]
    · intro h
      rw [hrows, h, zero_comp]
  apply le_antisymm
  · apply (totalDegree_le_iff_row _ _).2
    intro i hi
    rw [hdeg]
    exact (totalDegree_le_iff_row _ _).1 le_rfl i (fun h => hi ((hz i).2 h))
  · apply (totalDegree_le_iff_row _ _).2
    intro i hi
    rw [← hdeg]
    exact (totalDegree_le_iff_row _ _).1 le_rfl i (fun h => hi ((hz i).1 h))

open Finset in
/-- Coefficient height under an integral affine change in the parameter. -/
theorem height_affine_le (P : Bivariate) (m a : ℕ) (hm : 1 ≤ m) (ha : a < m) :
    height (affine P m a) ≤ (P.totalDegree + 1) * height P * (2*m)^P.totalDegree := by
  classical
  let d := P.totalDegree
  let Q := affine P (m : ℤ) (a : ℤ)
  unfold height at ⊢
  apply Finset.sup_le
  intro s hs
  let i := s 0
  let j := s 1
  let f := (asY P).coeff i
  have hr : (asY Q).coeff i = f.comp (C (a : ℤ) + C (m : ℤ) * X) := by
    rw [asY_affine, Polynomial.coeff_map]; rfl
  have hformula : ((asY Q).coeff i).coeff j =
      ∑ k ∈ f.support, ((k.choose j : ℕ) : ℤ) * f.coeff k * (a : ℤ)^(k-j) * (m : ℤ)^j := by
    rw [hr, ← show (X + C (a : ℤ)).comp (C (m : ℤ) * X) = C (a : ℤ) + C (m : ℤ) * X by simp [add_comm],
      ← comp_assoc, ← taylor_apply, comp_C_mul_X_coeff, taylor_coeff, hasseDeriv_apply]
    rw [Polynomial.sum_def]
    change (Polynomial.evalRingHom (a : ℤ)) (∑ n ∈ f.support,
      Polynomial.monomial (n-j) ((↑(n.choose j) : ℤ) * f.coeff n)) * _ = _
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    change (Polynomial.monomial (n-j) ((↑(n.choose j) : ℤ) * f.coeff n)).eval (a : ℤ) * _ = _
    rw [Polynomial.eval_monomial]
  have hsize (k : ℕ) (hk : k ∈ f.support) : k ≤ d := by
    have h := (totalDegree_le_iff_coeff P d).1 le_rfl i k (Polynomial.mem_support_iff.1 hk)
    omega
  have hcoeff (k : ℕ) (hk : k ∈ f.support) : (f.coeff k).natAbs ≤ height P := by
    change (((asY P).coeff i).coeff k).natAbs ≤ _
    rw [coefficient_pair]
    exact Finset.le_sup (f := fun r => (P.coeff r).natAbs)
      (MvPolynomial.mem_support_iff.2 (by rw [← coefficient_pair]; exact Polynomial.mem_support_iff.1 hk))
  have hcard : f.support.card ≤ d+1 := by
    simpa using (Finset.card_le_card (t := Finset.range (d+1))
      (fun k hk => Finset.mem_range.2 (Nat.lt_succ_of_le (hsize k hk))))
  rw [← coefficient_pair_index s, ← coefficient_pair, hformula]
  calc
    _ ≤ ∑ k ∈ f.support, (((k.choose j : ℕ) : ℤ) * f.coeff k * (a : ℤ)^(k-j) * (m : ℤ)^j).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ _k ∈ f.support, height P * (2*m)^d := by
      apply Finset.sum_le_sum
      intro k hk
      simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
      by_cases hkj : j ≤ k
      · have hchoose : k.choose j ≤ 2^k := by
          rw [← Nat.sum_range_choose]
          exact Finset.single_le_sum (f := k.choose) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
        calc
          _ ≤ 2^k * height P * m^(k-j) * m^j := by
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hchoose (hcoeff k hk))
              (Nat.pow_le_pow_left ha.le _)) le_rfl
          _ = height P * (2*m)^k := by
            have he : m^(k-j) * m^j = m^k := by rw [← pow_add, Nat.sub_add_cancel hkj]
            calc
              _ = height P * (2^k * (m^(k-j) * m^j)) := by ring
              _ = _ := by rw [he, mul_pow]
          _ ≤ height P * (2*m)^d := by
            apply Nat.mul_le_mul_left
            exact pow_le_pow_right₀ (by omega : 1 ≤ 2*m) (hsize k hk)
      · simp [Nat.choose_eq_zero_of_lt (by omega : k < j)]
    _ = f.support.card * (height P * (2*m)^d) := by simp [nsmul_eq_mul]
    _ ≤ (d+1) * height P * (2*m)^d := by
      rw [mul_assoc]; exact Nat.mul_le_mul_right _ hcard

private theorem complexity_affine_bound (P : Bivariate) (m a : ℕ)
    (hm : 1 ≤ m) (ha : a < m) (hi : Irreducible (genericFiber P)) :
    complexity (affine P m a) ≤ 2 * progressionComplexity P m := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let Q := affine P (m : ℤ) (a : ℤ)
  let d : ℝ := P.totalDegree
  have hP : P ≠ 0 := by intro he; exact hi.ne_zero (by simp [he, genericFiber, asY])
  have hQ : Q ≠ 0 := by
    intro he
    exact (irreducible_genericFiber_affine P m a hm' hi).ne_zero
      (by change genericFiber Q = 0; simp [he, genericFiber, asY])
  have hpH : (0 : ℝ) < height P := by exact_mod_cast Hilbert326.height_pos P hP
  have hqH : (0 : ℝ) < height Q := by exact_mod_cast Hilbert326.height_pos Q hQ
  have hq1 : (1 : ℝ) ≤ height Q := by
    exact_mod_cast (show 1 ≤ height Q from Hilbert326.height_pos Q hQ)
  have hp1 : (1 : ℝ) ≤ height P := by
    exact_mod_cast (show 1 ≤ height P from Hilbert326.height_pos P hP)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog := Real.log_le_log (show 0 < 2 * (height Q : ℝ) by positivity)
    (show 2 * (height Q : ℝ) ≤ 2 * (height P : ℝ) * (d+1) * (2*(m : ℝ))^P.totalDegree by
      have hb : (height Q : ℝ) ≤ (d+1) * (height P : ℝ) * (2*(m : ℝ))^P.totalDegree := by
        dsimp [d, Q]; exact_mod_cast height_affine_le P m a hm ha
      calc
        _ ≤ 2 * ((d+1) * (height P : ℝ) * (2*(m : ℝ))^P.totalDegree) :=
          mul_le_mul_of_nonneg_left hb (by norm_num)
        _ = _ := by ring)
  rw [Real.log_mul (y := (2*(m : ℝ))^P.totalDegree) (by positivity) (by positivity),
    Real.log_mul (y := d+1) (by positivity) (by positivity), Real.log_pow] at hlog
  have hld := Real.log_le_sub_one_of_pos (show 0 < d+1 by linarith)
  have hlp := Real.log_nonneg (show 1 ≤ 2 * (height P : ℝ) by linarith)
  have hlm := Real.log_nonneg (show 1 ≤ 2 * (m : ℝ) by linarith)
  change complexity Q ≤ 2 * progressionComplexity P m
  unfold complexity progressionComplexity
  rw [totalDegree_affine P m a hm']
  change 2 + d + Real.log (2 * (height Q : ℝ)) ≤
    2 * (2 + d + Real.log (2 * (height P : ℝ)) + d * Real.log (2 * (m : ℝ)))
  change Real.log (2 * (height Q : ℝ)) ≤
    Real.log (2 * (height P : ℝ)) + Real.log (d+1) + d * Real.log (2 * (m : ℝ)) at hlog
  linarith [mul_nonneg hd hlm]

/-- The exact progression corollary follows from the exact prime corollary. -/
theorem progression_of_prime_exact (hPrime : PrimeStatement) : ProgressionStatement := by
  apply progression_of_prime hPrime
  · intro P m a hm _
    exact totalDegree_affine P m a (by exact_mod_cast (show m ≠ 0 by omega))
  · refine ⟨64, by norm_num, ?_⟩
    intro P m a _ hi hm ha
    let Q := affine P (m : ℤ) (a : ℤ)
    let A := complexity Q
    let B := progressionComplexity P m
    have hAB : A ≤ 2*B := complexity_affine_bound P m a hm ha hi
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hQ : Q ≠ 0 := by
      intro he
      exact (irreducible_genericFiber_affine P m a hm' hi).ne_zero
        (by change genericFiber Q = 0; simp [he, genericFiber, asY])
    have hH : (1 : ℝ) ≤ height Q := by
      exact_mod_cast (show 1 ≤ height Q from Hilbert326.height_pos Q hQ)
    have hA : 2 ≤ A := by
      dsimp [A, complexity]
      linarith [Real.log_nonneg (show 1 ≤ 2 * (height Q : ℝ) by linarith),
        Nat.cast_nonneg (α := ℝ) Q.totalDegree]
    have hB : 1 ≤ B := by linarith
    have hLog : Real.log (2*A) ≤ Real.log 2 + Real.log (2*B) := calc
      _ ≤ Real.log (2*(2*B)) := Real.log_le_log (by linarith) (by linarith)
      _ = _ := Real.log_mul (x := 2) (by norm_num) (by linarith)
    have hLB : Real.log 2 ≤ Real.log (2*B) := Real.log_le_log (by norm_num) (by linarith)
    have hlogA : 0 ≤ Real.log (2*A) := Real.log_nonneg (by linarith)
    have hlogB : Real.log (2*A) ≤ 2*Real.log (2*B) := by linarith
    change primeScale P.totalDegree A ≤ 64 * primeScale P.totalDegree B
    unfold primeScale
    calc
      _ ≤ (P.totalDegree : ℝ)^4 * (2*B)^2 * (2*Real.log (2*B))^4 := by
        gcongr <;> linarith
      _ = _ := by ring

end Hilbert326.Revised
