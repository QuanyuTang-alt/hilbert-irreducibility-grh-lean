module

public import Hilbert326.RuppertRank
public import Hilbert326.NoetherReduction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases

/-! Integral determinant forms for the total-degree Ruppert test. -/

public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial

variable {k : Type*} [CommRing k]

private theorem ruppertBasis_repr (d : ℕ) (P : ruppertSpace k d) (m : RuppertMonomial d) :
    (ruppertBasis k d).repr P m = P.val.coeff m.val := rfl

private theorem ruppertBasis_val (d : ℕ) (m : RuppertMonomial d) :
    ((ruppertBasis k d) m).val = monomial m.val 1 := by
  classical
  ext n
  by_cases hn : n.sum (fun _ a => a) ≤ d
  · let n' : RuppertMonomial d := ⟨n, hn⟩
    rw [← ruppertBasis_repr d _ n', Module.Basis.repr_self, Finsupp.single_apply, coeff_monomial]
    have hin : m = n' ↔ m.val = n := Subtype.ext_iff
    simp only [hin]
  · have hz : (((ruppertBasis k d) m).val).coeff n = 0 := by
      by_contra h
      exact hn ((le_totalDegree (mem_support_iff.mpr h)).trans
        ((mem_restrictTotalDegree _ _ _).mp ((ruppertBasis k d) m).property))
    rw [hz, coeff_monomial]
    have hne : m.val ≠ n := fun h => hn (by rw [← h]; exact m.property)
    simp [hne]

theorem ruppertMatrix_inl (d : ℕ) (F : MvPolynomial (Fin 2) k) (hF : F.totalDegree ≤ d)
    (r : RuppertMonomial (d+(d-1))) (c : RuppertMonomial (d-1)) :
    ruppertMatrix d F hF r (Sum.inl c) =
      (ruppertEquation (0 : Fin 2) 1 F (monomial c.val 1) 0).coeff r.val := by
  rw [ruppertMatrix, LinearMap.toMatrix_apply, ruppertBasis_repr]
  change (ruppertEquation (0 : Fin 2) 1 F
    (((ruppertBasis k (d-1)).prod (ruppertBasis k (d-1)) (Sum.inl c)).1.val)
    (((ruppertBasis k (d-1)).prod (ruppertBasis k (d-1)) (Sum.inl c)).2.val)).coeff r.val = _
  rw [Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd, ruppertBasis_val]
  rfl

theorem ruppertMatrix_inr (d : ℕ) (F : MvPolynomial (Fin 2) k) (hF : F.totalDegree ≤ d)
    (r : RuppertMonomial (d+(d-1))) (c : RuppertMonomial (d-1)) :
    ruppertMatrix d F hF r (Sum.inr c) =
      (ruppertEquation (0 : Fin 2) 1 F 0 (monomial c.val 1)).coeff r.val := by
  rw [ruppertMatrix, LinearMap.toMatrix_apply, ruppertBasis_repr]
  change (ruppertEquation (0 : Fin 2) 1 F
    (((ruppertBasis k (d-1)).prod (ruppertBasis k (d-1)) (Sum.inr c)).1.val)
    (((ruppertBasis k (d-1)).prod (ruppertBasis k (d-1)) (Sum.inr c)).2.val)).coeff r.val = _
  rw [Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd, ruppertBasis_val]
  rfl

private theorem ruppertEquation_map {l : Type*} [CommRing l] (φ : k →+* l)
    (F G H : MvPolynomial (Fin 2) k) :
    MvPolynomial.map φ (ruppertEquation (0 : Fin 2) 1 F G H) =
      ruppertEquation (0 : Fin 2) 1 (MvPolynomial.map φ F) (MvPolynomial.map φ G)
        (MvPolynomial.map φ H) := by
  simp only [ruppertEquation, map_add, map_sub, map_mul, pderiv_map]

/-- The coefficient matrix commutes with entrywise specialization. -/
theorem ruppertMatrix_map {l : Type*} [CommRing l] (d : ℕ) (φ : k →+* l)
    (F : MvPolynomial (Fin 2) k) (hF : F.totalDegree ≤ d)
    (hmap : (MvPolynomial.map φ F).totalDegree ≤ d) :
    (ruppertMatrix d F hF).map φ = ruppertMatrix d (MvPolynomial.map φ F) hmap := by
  ext r c
  cases c with
  | inl c =>
    simp only [Matrix.map_apply, ruppertMatrix_inl, ← coeff_map, ruppertEquation_map,
      MvPolynomial.map_monomial, map_one, map_zero]
  | inr c =>
    simp only [Matrix.map_apply, ruppertMatrix_inr, ← coeff_map, ruppertEquation_map,
      MvPolynomial.map_monomial, map_one, map_zero]

/-- A polynomial with independent coefficient variables and all monomials
of degree at most d. -/
def ruppertGenericPolynomial (d : ℕ) :
    MvPolynomial (Fin 2) (MvPolynomial (RuppertMonomial d) ℤ) :=
  ∑ s : RuppertMonomial d, monomial s.val (X s)

theorem ruppertGenericPolynomial_degree (d : ℕ) :
    (ruppertGenericPolynomial d).totalDegree ≤ d := by
  unfold ruppertGenericPolynomial
  exact totalDegree_finsetSum_le (fun s _ => (totalDegree_monomial_le s.val _).trans s.property)

private theorem ruppertGenericPolynomial_eval (d : ℕ) (F : MvPolynomial (Fin 2) k)
    (hF : F.totalDegree ≤ d) :
    MvPolynomial.map (eval₂Hom (Int.castRingHom k) (fun s : RuppertMonomial d => F.coeff s.val))
      (ruppertGenericPolynomial d) = F := by
  classical
  ext n
  simp only [ruppertGenericPolynomial, map_sum, map_monomial, coe_eval₂Hom, eval₂_X,
    coeff_sum, coeff_monomial]
  by_cases hn : n.sum (fun _ a => a) ≤ d
  · let s : RuppertMonomial d := ⟨n, hn⟩
    rw [Finset.sum_eq_single s]
    · simp [s]
    · intro b _ hb
      exact ite_eq_right (fun h => hb (Subtype.ext h))
    · simp
  · have hz : F.coeff n = 0 := by
      by_contra h
      exact hn ((le_totalDegree (mem_support_iff.mpr h)).trans hF)
    rw [hz]
    apply Finset.sum_eq_zero
    intro b _
    have hne : b.val ≠ n := fun he => hn (by rw [← he]; exact b.property)
    simp only [ite_eq_right hne]

/-- A square coefficient minor times a chosen highest-degree coefficient. -/
def integralRuppertForm (d r : ℕ) (top : RuppertMonomial d)
    (row : Fin r → RuppertMonomial (d+(d-1)))
    (col : Fin r → RuppertMonomial (d-1) ⊕ RuppertMonomial (d-1)) :
    MvPolynomial (RuppertMonomial d) ℤ :=
  X top * ((ruppertMatrix d (ruppertGenericPolynomial d)
    (ruppertGenericPolynomial_degree d)).submatrix row col).det

theorem integralRuppertForm_eval (d r : ℕ) (top : RuppertMonomial d)
    (row : Fin r → RuppertMonomial (d+(d-1)))
    (col : Fin r → RuppertMonomial (d-1) ⊕ RuppertMonomial (d-1))
    (F : MvPolynomial (Fin 2) k) (hF : F.totalDegree ≤ d) :
    (integralRuppertForm d r top row col).eval₂ (Int.castRingHom k) (fun s => F.coeff s.val) =
      F.coeff top.val * ((ruppertMatrix d F hF).submatrix row col).det := by
  classical
  let f := eval₂Hom (Int.castRingHom k) (fun s : RuppertMonomial d => F.coeff s.val)
  have hmap : MvPolynomial.map f (ruppertGenericPolynomial d) = F :=
    ruppertGenericPolynomial_eval d F hF
  have hm := ruppertMatrix_map d f (ruppertGenericPolynomial d)
    (ruppertGenericPolynomial_degree d) (hmap.symm ▸ hF)
  have hm' :
      (ruppertMatrix d (ruppertGenericPolynomial d) (ruppertGenericPolynomial_degree d)).map f =
        ruppertMatrix d F hF := by
    rw [hm]
    ext i j
    cases j <;> simp only [ruppertMatrix_inl, ruppertMatrix_inr, hmap]
  change f (integralRuppertForm d r top row col) = _
  rw [integralRuppertForm, map_mul, RingHom.map_det]
  change f (X top) * ((((ruppertMatrix d (ruppertGenericPolynomial d)
    (ruppertGenericPolynomial_degree d)).map f).submatrix row col).det) = _
  rw [hm']
  simp only [f, eval₂Hom_X']

/-- The size of a maximal minor in the irreducible case. -/
@[expose] def ruppertMinorSize (d : ℕ) : ℕ := 2 * Fintype.card (RuppertMonomial (d-1)) - 1

/-- A highest-degree monomial and a maximal minor that jointly certify an
irreducible polynomial of degree d. -/
structure IntegralRuppertCertificate (d : ℕ) where
  top : RuppertMonomial d
  top_degree : top.val.sum (fun _ n => n) = d
  row : Fin (ruppertMinorSize d) → RuppertMonomial (d+(d-1))
  col : Fin (ruppertMinorSize d) → RuppertMonomial (d-1) ⊕ RuppertMonomial (d-1)

/-- The integral coefficient form encoded by the certificate. -/
@[expose] def IntegralRuppertCertificate.form {d : ℕ} (b : IntegralRuppertCertificate d) :
    MvPolynomial (RuppertMonomial d) ℤ :=
  integralRuppertForm d (ruppertMinorSize d) b.top b.row b.col

theorem IntegralRuppertCertificate.vanishes_of_degree_lt {d : ℕ}
    (b : IntegralRuppertCertificate d) (F : MvPolynomial (Fin 2) k)
    (hF : F.totalDegree < d) :
    b.form.eval₂ (Int.castRingHom k) (fun s => F.coeff s.val) = 0 := by
  rw [IntegralRuppertCertificate.form, integralRuppertForm_eval _ _ _ _ _ _ hF.le]
  have hz : F.coeff b.top.val = 0 := by
    by_contra hn
    have hh := le_totalDegree (mem_support_iff.mpr hn)
    rw [b.top_degree] at hh
    omega
  rw [hz, zero_mul]

theorem IntegralRuppertCertificate.vanishes_of_reducible {l : Type*} [Field l] [CharZero l]
    {d : ℕ} (b : IntegralRuppertCertificate d) (F : MvPolynomial (Fin 2) l)
    (hF : F.totalDegree ≤ d) (hd : 0 < d) (hR : ¬ Irreducible F) :
    b.form.eval₂ (Int.castRingHom l) (fun s => F.coeff s.val) = 0 := by
  by_cases he : F.totalDegree = d
  · have hr := ruppertMatrix_rank_reducible d F he hd hR
    have hlt : (ruppertMatrix d F he.le).rank < ruppertMinorSize d := by
      unfold ruppertMinorSize
      omega
    rw [IntegralRuppertCertificate.form, integralRuppertForm_eval _ _ _ _ _ _ hF,
      matrix_minor_det_zero_of_rank_lt _ _ hlt, mul_zero]
  · exact b.vanishes_of_degree_lt F (lt_of_le_of_ne hF he)

/-- An irreducible polynomial over an algebraically closed field of
characteristic zero has a nonvanishing integral Ruppert form. -/
theorem exists_integralRuppertCertificate {l : Type*} [Field l] [IsAlgClosed l] [CharZero l]
    (F : MvPolynomial (Fin 2) l) (hI : Irreducible F) (d : ℕ) (hd : 0 < d)
    (hF : F.totalDegree = d) :
    ∃ b : IntegralRuppertCertificate d,
      b.form.eval₂ (Int.castRingHom l) (fun s => F.coeff s.val) ≠ 0 := by
  classical
  obtain ⟨s, hs, hsd⟩ := Finset.exists_mem_eq_sup F.support
    (support_nonempty.mpr hI.ne_zero) (fun t => t.sum (fun _ a => a))
  have he : s.sum (fun _ a => a) = d := hsd.symm.trans hF
  let top : RuppertMonomial d := ⟨s, he.le⟩
  have hr := ruppertMatrix_rank_irreducible d F hF hd hI
  have hle : ruppertMinorSize d ≤ (ruppertMatrix d F hF.le).rank := by
    unfold ruppertMinorSize
    omega
  obtain ⟨row, col, hne⟩ := exists_matrix_minor_det_ne_zero (ruppertMatrix d F hF.le) _ hle
  refine ⟨⟨top, he, row, col⟩, ?_⟩
  change (integralRuppertForm d _ top row col).eval₂ (Int.castRingHom l) (fun s => F.coeff s.val) ≠ 0
  rw [integralRuppertForm_eval _ _ _ _ _ _ hF.le]
  exact mul_ne_zero (mem_support_iff.mp hs) hne

/-- The integral form vanishes on products of two nonconstant integer
polynomials in its coefficient degree range. -/
theorem IntegralRuppertCertificate.vanishes_of_integer_product {d : ℕ}
    (b : IntegralRuppertCertificate d) (hd : 0 < d) (U V : MvPolynomial (Fin 2) ℤ)
    (hU : 0 < U.totalDegree) (hV : 0 < V.totalDegree) (hUV : (U*V).totalDegree ≤ d) :
    b.form.eval (fun s => (U*V).coeff s.val) = 0 := by
  let φ := Int.castRingHom ℚ
  have deg (P : MvPolynomial (Fin 2) ℤ) : (P.map φ).totalDegree = P.totalDegree := by
    simp only [MvPolynomial.totalDegree, support_map_of_injective P (f := φ) Int.cast_injective]
  have hR : ¬ Irreducible ((U*V).map φ) := by
    rw [map_mul, irreducible_mul_iff]
    rintro (⟨_,h⟩ | ⟨_,h⟩)
    · exact hV.ne' ((deg V).symm.trans (isUnit_iff_totalDegree_of_isReduced.mp h).2)
    · exact hU.ne' ((deg U).symm.trans (isUnit_iff_totalDegree_of_isReduced.mp h).2)
  have hz := b.vanishes_of_reducible ((U*V).map φ) ((deg _).trans_le hUV) hd hR
  apply Int.cast_injective (α := ℚ)
  change φ (b.form.eval₂ (RingHom.id ℤ) (fun s => (U*V).coeff s.val)) = φ 0
  rw [eval₂_comp_left, RingHom.comp_id, map_zero]
  change b.form.eval₂ (Int.castRingHom ℚ) (fun s => φ ((U * V).coeff s.val)) = 0
  simpa only [coeff_map] using hz

/-- A nonzero certificate preserves degree and absolute irreducibility after
specialization in any characteristic. -/
theorem IntegralRuppertCertificate.absolute_of_eval_ne_zero {l : Type*} [Field l] {d : ℕ}
    (b : IntegralRuppertCertificate d) (hd : 0 < d) (F : MvPolynomial (Fin 2) l)
    (hF : F.totalDegree ≤ d)
    (hn : b.form.eval₂ (Int.castRingHom l) (fun s => F.coeff s.val) ≠ 0) :
    F.totalDegree = d ∧
      ∀ (E : Type*) [Field E] [Algebra l E], Irreducible (F.map (algebraMap l E)) := by
  have hlow (P : MvPolynomial (Fin 2) ℤ) (hp : P.totalDegree < d) :
      b.form.eval (fun s => P.coeff s.val) = 0 := by
    change b.form.eval₂ (Int.castRingHom ℤ) (fun s => P.coeff s.val) = 0
    exact b.vanishes_of_degree_lt P hp
  have hfactor (P Q : MvPolynomial (Fin 2) ℤ) :=
    b.vanishes_of_integer_product hd P Q
  exact ⟨(degree_and_irreducible_of_integralCoefficientForm_ne_zero b.form
    Subtype.val hd hlow hfactor F hF hn).1,
    fun E _ _ => absolute_of_integralCoefficientForm_ne_zero b.form
      Subtype.val hd hlow hfactor F hF hn E⟩

end Hilbert326.Revised
