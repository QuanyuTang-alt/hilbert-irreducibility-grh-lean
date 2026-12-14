module

public import Hilbert326.BivariateMahler
public import Hilbert326.ComponentGalois
public import Hilbert326.PrimitiveLogHeight

/-! Actual bivariate coordinate identification and the lexicographic leading
coefficient needed by the normalized-factor height estimate. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial MvPolynomial
open scoped MonomialOrder

/-- Coordinate 0 is the outer variable and coordinate 1 is the inner variable. -/
def nestedEquiv (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin 2) R ≃+* R[X][X] :=
  (MvPolynomial.finSuccEquiv R 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingEquiv)

theorem nested_coefficient (R : Type*) [CommSemiring R]
    (F : MvPolynomial (Fin 2) R) (i j : ℕ) :
    ((nestedEquiv R F).coeff i).coeff j = F.coeff ((Finsupp.single (0 : Fin 1) j).cons i) := by
  change (((MvPolynomial.finSuccEquiv R 1 F).map
    (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingHom).coeff i).coeff j = _
  rw [Polynomial.coeff_map]
  change (MvPolynomial.uniqueAlgEquiv R (Fin 1) ((MvPolynomial.finSuccEquiv R 1 F).coeff i)).coeff j = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv, MvPolynomial.finSuccEquiv_coeff_coeff]
  rfl

/-- On two exponent coordinates, the monomial-order lex comparison has its
ordinary explicit meaning. -/
theorem bivariate_lex_le_iff (s t : Fin 2 →₀ ℕ) :
    s ≼[MonomialOrder.lex] t ↔ s 0 < t 0 ∨ (s 0 = t 0 ∧ s 1 ≤ t 1) := by
  rw [MonomialOrder.lex_le_iff, le_iff_lt_or_eq]
  constructor
  · rintro (h | h)
    · obtain ⟨i, he, hi⟩ := Finsupp.Lex.lt_iff.mp h
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr ⟨he 0 (by decide), hi.le⟩
    · have he : s = t := congrArg ofLex h
      exact Or.inr ⟨congrArg (fun u : Fin 2 →₀ ℕ => u 0) he,
        (congrArg (fun u : Fin 2 →₀ ℕ => u 1) he).le⟩
  · rintro (h | ⟨h0, h1⟩)
    · left
      exact Finsupp.Lex.lt_iff.mpr ⟨0, by intro j hj; omega, h⟩
    · rcases lt_or_eq_of_le h1 with h1 | h1
      · left
        apply Finsupp.Lex.lt_iff.mpr
        refine ⟨1, ?_, h1⟩
        intro j hj
        have hj0 : j = 0 := by fin_cases j <;> simp_all
        subst j
        exact h0
      · right
        apply congrArg toLex
        ext i
        fin_cases i <;> assumption

/-- The actual nested leading coefficient is precisely the lexicographic
leading coefficient of the multivariate polynomial. -/
theorem nestedLeading_eq_lex (R : Type*) [CommSemiring R] [Nontrivial R]
    (F : MvPolynomial (Fin 2) R) (hF : F ≠ 0) :
    (nestedEquiv R F).leadingCoeff.leadingCoeff = MonomialOrder.lex.leadingCoeff F := by
  classical
  let p := nestedEquiv R F
  have hp : p ≠ 0 := fun hz => hF ((nestedEquiv R).injective (hz.trans (map_zero _).symm))
  let i := p.natDegree
  let j := p.leadingCoeff.natDegree
  let s := (Finsupp.single (0 : Fin 1) j).cons i
  have hs0 : s 0 = i := Finsupp.cons_zero _ _
  have hs1 : s 1 = j := by
    change ((Finsupp.single (0 : Fin 1) j).cons i) (Fin.succ (0 : Fin 1)) = j
    rw [Finsupp.cons_succ, Finsupp.single_eq_same]
  have hc : F.coeff s = p.leadingCoeff.leadingCoeff := by
    rw [← nested_coefficient R F i j]
    rfl
  have hs : s ∈ F.support := by
    rw [MvPolynomial.mem_support_iff, hc]
    exact Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hmax : ∀ t ∈ F.support, t ≼[MonomialOrder.lex] s := by
    intro t ht
    let u := (Finsupp.single (0 : Fin 1) (t 1)).cons (t 0)
    have hu : u = t := by
      ext k
      fin_cases k
      · simp [u]
      · change ((Finsupp.single (0 : Fin 1) (t 1)).cons (t 0)) (Fin.succ (0 : Fin 1)) = t 1
        rw [Finsupp.cons_succ, Finsupp.single_eq_same]
    have hcoeff : (p.coeff (t 0)).coeff (t 1) ≠ 0 := by
      rw [nested_coefficient]
      change F.coeff u ≠ 0
      rw [hu]
      exact MvPolynomial.mem_support_iff.mp ht
    have hrow : p.coeff (t 0) ≠ 0 := by intro hz; simp [hz] at hcoeff
    have h0 : t 0 ≤ i := Polynomial.le_natDegree_of_ne_zero hrow
    rw [bivariate_lex_le_iff, hs0, hs1]
    rcases lt_or_eq_of_le h0 with hlt | he
    · exact Or.inl hlt
    · right
      refine ⟨he, ?_⟩
      rw [he] at hcoeff
      exact Polynomial.le_natDegree_of_ne_zero hcoeff
  have hdeg : MonomialOrder.lex.degree F = s := by
    apply MonomialOrder.lex.toSyn.injective
    exact le_antisymm ((MonomialOrder.lex.degree_le_iff).mpr hmax) (MonomialOrder.lex.le_degree hs)
  rw [MonomialOrder.leadingCoeff, hdeg, hc]

/-- Every actual nested row degree is bounded by the multivariate total degree. -/
theorem nested_row_degree_le {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin 2) R) (i : ℕ) (hi : (nestedEquiv R F).coeff i ≠ 0) :
    i + ((nestedEquiv R F).coeff i).natDegree ≤ F.totalDegree := by
  let j := ((nestedEquiv R F).coeff i).natDegree
  have hc : F.coeff ((Finsupp.single (0 : Fin 1) j).cons i) ≠ 0 := by
    rw [← nested_coefficient]
    exact Polynomial.leadingCoeff_ne_zero.mpr hi
  have H := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hc)
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two, Finsupp.cons_zero,
    show ((Finsupp.single (0 : Fin 1) j).cons i) 1 = j from by
      change ((Finsupp.single (0 : Fin 1) j).cons i) (Fin.succ (0 : Fin 1)) = j
      rw [Finsupp.cons_succ, Finsupp.single_eq_same]] using H

theorem nested_outer_degree_le {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin 2) R) : (nestedEquiv R F).natDegree ≤ F.totalDegree := by
  by_cases hF : F = 0
  · simp [hF]
  have hp : nestedEquiv R F ≠ 0 := fun hz => hF ((nestedEquiv R).injective (hz.trans (map_zero _).symm))
  exact (Nat.le_add_right _ _).trans (nested_row_degree_le F (nestedEquiv R F).natDegree
    (Polynomial.leadingCoeff_ne_zero.mpr hp))

/-- Each coefficient is bounded with an exponent linear in the actual total degree. -/
theorem complex_mv_coeff_norm_le (F : MvPolynomial (Fin 2) ℂ) (s : Fin 2 →₀ ℕ) :
    ‖F.coeff s‖ ≤ (2 : ℝ)^(2*F.totalDegree) * Real.exp (bivariateLogMahler (nestedEquiv ℂ F)) := by
  let p := nestedEquiv ℂ F
  have hs : (Finsupp.single (0 : Fin 1) (s 1)).cons (s 0) = s := by
    ext k
    fin_cases k
    · simp
    · change ((Finsupp.single (0 : Fin 1) (s 1)).cons (s 0)) (Fin.succ (0 : Fin 1)) = s 1
      rw [Finsupp.cons_succ, Finsupp.single_eq_same]
  have H := bivariate_coeff_norm_le p (s 0) (s 1)
  rw [nested_coefficient, hs] at H
  by_cases hrow : p.coeff (s 0) = 0
  · have hc : F.coeff s = 0 := by
      rw [← hs, ← nested_coefficient, hrow, Polynomial.coeff_zero]
    rw [hc, norm_zero]
    positivity
  have hinner : (p.coeff (s 0)).natDegree ≤ F.totalDegree :=
    (Nat.le_add_left _ _).trans (nested_row_degree_le F (s 0) hrow)
  have hdegree : p.natDegree + (p.coeff (s 0)).natDegree ≤ 2*F.totalDegree := by
    have ho : p.natDegree ≤ F.totalDegree := nested_outer_degree_le F
    omega
  exact H.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdegree) (Real.exp_nonneg _))

/-- Nested coordinate identification commutes with an injective or noninjective
coefficient homomorphism alike. -/
theorem nestedEquiv_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    nestedEquiv S (MvPolynomial.map φ F) =
      (nestedEquiv R F).map (Polynomial.mapRingHom φ) := by
  ext i j
  rw [nested_coefficient, MvPolynomial.coeff_map, Polynomial.coeff_map]
  change φ (F.coeff ((Finsupp.single (0 : Fin 1) j).cons i)) =
    (((nestedEquiv R F).coeff i).map φ).coeff j
  rw [Polynomial.coeff_map, nested_coefficient]

/-- A lex-normalized actual divisor and its normalized cofactor have
nonnegative measures, so the original leading scalar times the factor has
measure at most that of the original polynomial. -/
theorem actual_factor_logMahler_le (F g : MvPolynomial (Fin 2) ℂ) (hF : F ≠ 0)
    (hmon : MonomialOrder.lex.Monic g) (hdvd : g ∣ F) :
    bivariateLogMahler (nestedEquiv ℂ (MvPolynomial.C (MonomialOrder.lex.leadingCoeff F) * g)) ≤
      bivariateLogMahler (nestedEquiv ℂ F) := by
  obtain ⟨h, he⟩ := hdvd
  have hh : h ≠ 0 := by intro hz; rw [hz, mul_zero] at he; exact hF he
  let h' := monomialNormalize MonomialOrder.lex h
  have hm : MonomialOrder.lex.Monic h' := monomialNormalize_monic _ h hh
  have hl : MonomialOrder.lex.leadingCoeff F = MonomialOrder.lex.leadingCoeff h := by
    rw [he, MonomialOrder.leadingCoeff_mul, hmon.leadingCoeff_eq_one, one_mul]
  have hcoef : MonomialOrder.lex.leadingCoeff h ≠ 0 := MonomialOrder.leadingCoeff_ne_zero_iff.mpr hh
  have heq : F = (MvPolynomial.C (MonomialOrder.lex.leadingCoeff F) * g) * h' := by
    rw [hl, mul_assoc, mul_comm g h', ← mul_assoc]
    change F = (MvPolynomial.C (MonomialOrder.lex.leadingCoeff h) *
      (MvPolynomial.C (MonomialOrder.lex.leadingCoeff h)⁻¹ * h)) * g
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hcoef, map_one, one_mul, mul_comm]
    exact he
  have hhn : h' ≠ 0 := hm.ne_zero
  have hneg : 0 ≤ bivariateLogMahler (nestedEquiv ℂ h') := by
    apply bivariateLogMahler_nonneg_of_nestedLeading_one
    rw [nestedLeading_eq_lex ℂ h' hhn]
    exact hm.leadingCoeff_eq_one
  have hA : MvPolynomial.C (MonomialOrder.lex.leadingCoeff F) * g ≠ 0 :=
    mul_ne_zero (by simpa using MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hF) hmon.ne_zero
  have heM : bivariateLogMahler (nestedEquiv ℂ F) =
      bivariateLogMahler (nestedEquiv ℂ (MvPolynomial.C (MonomialOrder.lex.leadingCoeff F) * g)) +
        bivariateLogMahler (nestedEquiv ℂ h') := by
    conv_lhs => rw [heq, map_mul]
    apply bivariateLogMahler_mul
    · exact fun hz => hA ((nestedEquiv ℂ).injective (hz.trans (map_zero _).symm))
    · exact fun hz => hhn ((nestedEquiv ℂ).injective (hz.trans (map_zero _).symm))
  linarith

/-- The original leading scalar times any actual normalized factor satisfies
a linear-degree coefficient bound in the original coefficient l1 norm. -/
theorem actual_factor_scaled_coeff_bound (F g : MvPolynomial (Fin 2) ℂ) (hF : F ≠ 0)
    (hmon : MonomialOrder.lex.Monic g) (hdvd : g ∣ F) (s : Fin 2 →₀ ℕ) :
    ‖MonomialOrder.lex.leadingCoeff F * g.coeff s‖ ≤
      (2 : ℝ)^(2*F.totalDegree) * bivariateCoeffSum (nestedEquiv ℂ F) := by
  let A := MvPolynomial.C (MonomialOrder.lex.leadingCoeff F) * g
  have hl : MonomialOrder.lex.leadingCoeff F ≠ 0 := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hF
  have hd : A.totalDegree ≤ F.totalDegree := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (by simpa using hl) hmon.ne_zero,
      MvPolynomial.totalDegree_C, zero_add]
    exact MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hF
  have hM := actual_factor_logMahler_le F g hF hmon hdvd
  have hbound := bivariateLogMahler_le_log_coeffSum (nestedEquiv ℂ F)
    (fun hz => hF ((nestedEquiv ℂ).injective (hz.trans (map_zero _).symm)))
  have hsum := bivariateCoeffSum_pos (nestedEquiv ℂ F)
    (fun hz => hF ((nestedEquiv ℂ).injective (hz.trans (map_zero _).symm)))
  have h := complex_mv_coeff_norm_le A s
  rw [MvPolynomial.coeff_C_mul] at h
  exact h.trans (mul_le_mul
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_le_mul_left 2 hd))
    ((Real.exp_le_exp.mpr (hM.trans hbound)).trans_eq (Real.exp_log hsum))
    (Real.exp_nonneg _) (by positivity))

/-- The actual nested coefficient l1 norm of an integer polynomial has the
quadratic support-count budget. -/
theorem integer_nested_coeffSum_le (F : Hilbert326.Bivariate) :
    bivariateCoeffSum (nestedEquiv ℂ (MvPolynomial.map (Int.castRingHom ℂ) F)) ≤
      ((F.totalDegree : ℝ)+1)^2 * Hilbert326.height F := by
  classical
  let p := nestedEquiv ℂ (MvPolynomial.map (Int.castRingHom ℂ) F)
  have hd : (MvPolynomial.map (Int.castRingHom ℂ) F).totalDegree = F.totalDegree := by
    simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective F
      (f := Int.castRingHom ℂ) Int.cast_injective]
  have hpdeg : p.natDegree ≤ F.totalDegree := hd ▸ nested_outer_degree_le (MvPolynomial.map (Int.castRingHom ℂ) F)
  have hcoeff (i j : ℕ) : ‖(p.coeff i).coeff j‖ ≤ Hilbert326.height F := by
    rw [nested_coefficient, MvPolynomial.coeff_map]
    change ‖(F.coeff ((Finsupp.single (0 : Fin 1) j).cons i) : ℂ)‖ ≤ _
    rw [Complex.norm_intCast]
    have H : ((F.coeff ((Finsupp.single (0 : Fin 1) j).cons i)).natAbs : ℝ) ≤ Hilbert326.height F := by
      by_cases h : F.coeff ((Finsupp.single (0 : Fin 1) j).cons i) = 0
      · simp [h]
      · exact_mod_cast Finset.le_sup (s := F.support) (f := fun s => (F.coeff s).natAbs)
          (MvPolynomial.mem_support_iff.mpr h)
    have he : |((F.coeff ((Finsupp.single (0 : Fin 1) j).cons i)) : ℝ)| =
        ((F.coeff ((Finsupp.single (0 : Fin 1) j).cons i)).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [he]
    exact H
  have hrow (i : ℕ) (hi : i ∈ p.support) : (p.coeff i).sum (fun _ c => ‖c‖) ≤
      ((F.totalDegree : ℝ)+1) * Hilbert326.height F := by
    have hri := Polynomial.mem_support_iff.mp hi
    have hrd : (p.coeff i).natDegree ≤ F.totalDegree := by
      have H : i + (p.coeff i).natDegree ≤ F.totalDegree :=
        hd ▸ nested_row_degree_le (MvPolynomial.map (Int.castRingHom ℂ) F) i hri
      omega
    have hcard : (p.coeff i).support.card ≤ F.totalDegree+1 := by
      calc
        _ ≤ (Finset.range (F.totalDegree+1)).card := Finset.card_le_card (fun j hj =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp j hj).trans hrd)))
        _ = _ := Finset.card_range _
    rw [Polynomial.sum_def]
    calc
      _ ≤ ∑ _j ∈ (p.coeff i).support, (Hilbert326.height F : ℝ) := Finset.sum_le_sum (fun j _ => hcoeff i j)
      _ = ((p.coeff i).support.card : ℝ) * Hilbert326.height F := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hcard : p.support.card ≤ F.totalDegree+1 := by
    calc
      _ ≤ (Finset.range (F.totalDegree+1)).card := Finset.card_le_card (fun i hi =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp i hi).trans hpdeg)))
      _ = _ := Finset.card_range _
  rw [bivariateCoeffSum, Polynomial.sum_def]
  calc
    _ ≤ ∑ _i ∈ p.support, (((F.totalDegree : ℝ)+1)*Hilbert326.height F) := Finset.sum_le_sum hrow
    _ = (p.support.card : ℝ)*(((F.totalDegree : ℝ)+1)*Hilbert326.height F) := by simp
    _ ≤ ((F.totalDegree : ℝ)+1)*(((F.totalDegree : ℝ)+1)*Hilbert326.height F) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by ring

/-- Every embedding of an actual normalized factor obeys the same bound,
because its image remains an actual normalized divisor of the integer polynomial. -/
theorem actual_factor_embedding_coeff_bound {K : Type*} [Field K] [CharZero K]
    (F : Hilbert326.Bivariate) (hF : F ≠ 0) (g : MvPolynomial (Fin 2) K)
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex (MvPolynomial.map (Int.castRingHom K) F))
    (φ : K →+* ℂ) (s : Fin 2 →₀ ℕ) :
    ‖φ (((MonomialOrder.lex.leadingCoeff F : ℤ) : K) * g.coeff s)‖ ≤
      (2 : ℝ)^(2*F.totalDegree) * ((F.totalDegree : ℝ)+1)^2 * Hilbert326.height F := by
  let f := MvPolynomial.map (Int.castRingHom ℂ) F
  let g' := MvPolynomial.map φ g
  have hcast : φ.comp (Int.castRingHom K) = Int.castRingHom ℂ := by ext z; simp
  have hmon : MonomialOrder.lex.Monic g' := by
    rw [MonomialOrder.Monic, monomialLeadingCoeff_map _ φ φ.injective, hg.2.1.leadingCoeff_eq_one, map_one]
  have hdvd : g' ∣ f := by
    obtain ⟨h, he⟩ := hg.2.2
    refine ⟨MvPolynomial.map φ h, ?_⟩
    have H := congrArg (MvPolynomial.map φ) he
    rw [MvPolynomial.map_map, hcast, map_mul] at H
    exact H
  have hfn : f ≠ 0 := fun hz => hF (MvPolynomial.map_injective (Int.castRingHom ℂ)
    Int.cast_injective (by simpa using hz))
  have hd : f.totalDegree = F.totalDegree := by
    simp only [f, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective F
      (f := Int.castRingHom ℂ) Int.cast_injective]
  have hl : MonomialOrder.lex.leadingCoeff f = ((MonomialOrder.lex.leadingCoeff F : ℤ) : ℂ) :=
    monomialLeadingCoeff_map _ _ Int.cast_injective _
  have H := actual_factor_scaled_coeff_bound f g' hfn hmon hdvd s
  rw [hl, MvPolynomial.coeff_map, hd] at H
  have he : φ (((MonomialOrder.lex.leadingCoeff F : ℤ) : K) * g.coeff s) =
      (((MonomialOrder.lex.leadingCoeff F : ℤ) : ℂ) * φ (g.coeff s)) := by simp
  rw [he]
  exact H.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (integer_nested_coeffSum_le F) (by positivity))

/-- The actual factor-coefficient bound has logarithm linear in the degree
and logarithmic height. -/
theorem factor_bound_le_exp (F : Hilbert326.Bivariate) (hF : F ≠ 0) :
    (2 : ℝ)^(2*F.totalDegree) * ((F.totalDegree : ℝ)+1)^2 * Hilbert326.height F ≤
      Real.exp (4*(F.totalDegree : ℝ) + Real.log (2*(Hilbert326.height F : ℝ))) := by
  have hH : (0 : ℝ) < Hilbert326.height F := by exact_mod_cast Hilbert326.height_pos F hF
  have h2 : Real.log 2 ≤ 1 := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at H
    exact H
  have hd : Real.log ((F.totalDegree : ℝ)+1) ≤ F.totalDegree := by
    simpa using Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (F.totalDegree : ℝ)+1)
  have hHlog : Real.log (Hilbert326.height F : ℝ) ≤ Real.log (2*(Hilbert326.height F : ℝ)) :=
    Real.log_le_log hH (by linarith)
  have he := Real.log_mul (x := (2 : ℝ)^(2*F.totalDegree) * ((F.totalDegree : ℝ)+1)^2)
    (y := Hilbert326.height F) (by positivity) hH.ne'
  have hlog : Real.log ((2 : ℝ)^(2*F.totalDegree) * ((F.totalDegree : ℝ)+1)^2 * Hilbert326.height F) ≤
      4*(F.totalDegree : ℝ) + Real.log (2*(Hilbert326.height F : ℝ)) := by
    rw [he, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2*F.totalDegree by positivity)]
  exact (Real.exp_log (by positivity : (0 : ℝ) <
      (2 : ℝ)^(2*F.totalDegree) * ((F.totalDegree : ℝ)+1)^2 * Hilbert326.height F)) ▸
    (Real.exp_le_exp.mpr hlog)

/-- Actual scaled coefficients in their true coefficient field satisfy the
conjugate bound exp(6M), directly from the original manuscript polynomial. -/
theorem primitive_factor_conjugate_height (P : Hilbert326.Bivariate) (hP : Hilbert326.asY P ≠ 0)
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P)))
    (φ : componentCoefficientField (k := ℚ) g →ₐ[ℚ] ℂ) (s : Fin 2 →₀ ℕ) :
    ‖φ (((MonomialOrder.lex.leadingCoeff (primitiveFiber P) : ℤ) : componentCoefficientField (k := ℚ) g) *
      (coefficientFieldPolynomial (k := ℚ) g).coeff s)‖ ≤ Real.exp (6 * Hilbert326.complexity P) := by
  let F := primitiveFiber P
  have hF : F ≠ 0 := by
    intro hz
    have H := (Hilbert326.asY P).primPart_ne_zero
    rw [← asY_primitiveFiber] at H
    change Hilbert326.asY F ≠ 0 at H
    rw [hz] at H
    exact H (by simp [Hilbert326.asY])
  obtain ⟨τ, hτ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := componentCoefficientField (k := ℚ) g)
    (E := AlgebraicClosure ℚ) (M := ℂ) φ
  have he : τ.comp (componentCoefficientField (k := ℚ) g).val = φ := hτ
  have hc := congrArg (fun p : MvPolynomial (Fin 2) (AlgebraicClosure ℚ) => p.coeff s)
    (coefficientFieldPolynomial_map (k := ℚ) g)
  rw [MvPolynomial.coeff_map] at hc
  have hφ : φ (((MonomialOrder.lex.leadingCoeff F : ℤ) : componentCoefficientField (k := ℚ) g) *
      (coefficientFieldPolynomial (k := ℚ) g).coeff s) =
      τ (((MonomialOrder.lex.leadingCoeff F : ℤ) : AlgebraicClosure ℚ) * g.coeff s) := by
    rw [← he, AlgHom.comp_apply, map_mul, map_intCast]
    change τ (((MonomialOrder.lex.leadingCoeff F : ℤ) : AlgebraicClosure ℚ) *
      (componentCoefficientField (k := ℚ) g).subtype ((coefficientFieldPolynomial (k := ℚ) g).coeff s)) =
      τ (((MonomialOrder.lex.leadingCoeff F : ℤ) : AlgebraicClosure ℚ) * g.coeff s)
    rw [hc]
  rw [hφ]
  have H := actual_factor_embedding_coeff_bound F hF g hg τ.toRingHom s
  have hscale := factor_bound_le_exp F hF
  have hd := primitiveFiber_totalDegree_le P hP
  have hh := primitiveFiber_logHeight_le P hP
  have hM : (P.totalDegree : ℝ) ≤ Hilbert326.complexity P := by
    have hn : P ≠ 0 := by intro hz; exact hP (by simp [hz, Hilbert326.asY])
    have hH : (1 : ℝ) ≤ Hilbert326.height P := by exact_mod_cast Hilbert326.height_pos P hn
    have hl : 0 ≤ Real.log (2*(Hilbert326.height P : ℝ)) := Real.log_nonneg (by linarith)
    unfold Hilbert326.complexity
    linarith
  have hexp : 4*(F.totalDegree : ℝ) + Real.log (2*(Hilbert326.height F : ℝ)) ≤ 6*Hilbert326.complexity P := by
    have hdr : (F.totalDegree : ℝ) ≤ P.totalDegree := by exact_mod_cast hd
    linarith
  exact H.trans (hscale.trans (Real.exp_le_exp.mpr hexp))

end Hilbert326.Revised
