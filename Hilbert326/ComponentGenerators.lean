module

public import Hilbert326.PrimitiveCurve
public import Hilbert326.SeparatingGrid

/-! The actual integral coefficient tuple generates the actual component field. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial IntermediateField

/-- The coefficient tuple, indexed by the actual support and scaled by a
nonzero rational integer, generates the actual coefficient field. -/
theorem scaled_component_coefficients_generate {σ K : Type*} [Field K] [CharZero K]
    (g : MvPolynomial σ K) (a : ℤ) (ha : a ≠ 0) :
    IntermediateField.adjoin ℚ (Set.range (fun s : g.support =>
      (a : componentCoefficientField (k := ℚ) g) *
        (coefficientFieldPolynomial (k := ℚ) g).coeff s.val)) = ⊤ := by
  classical
  let L := componentCoefficientField (k := ℚ) g
  let u (s : g.support) : L := (a : L) * (coefficientFieldPolynomial (k := ℚ) g).coeff s.val
  let T := IntermediateField.adjoin ℚ (Set.range u)
  apply (IntermediateField.map_injective L.val)
  rw [← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact y.property
  · change IntermediateField.adjoin ℚ (g.coeffs : Set K) ≤ T.map L.val
    apply IntermediateField.adjoin_le_iff.mpr
    intro c hc
    obtain ⟨s, hs, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    have hu : u ⟨s, hs⟩ ∈ T := IntermediateField.subset_adjoin ℚ _ ⟨⟨s, hs⟩, rfl⟩
    have humap : (a : K) * g.coeff s ∈ T.map L.val := by
      have hcoeff := congrArg (fun p : MvPolynomial σ K => p.coeff s)
        (coefficientFieldPolynomial_map (k := ℚ) g)
      rw [MvPolynomial.coeff_map] at hcoeff
      have he : L.val (u ⟨s, hs⟩) = (a : K) * g.coeff s := by
        simp only [u, map_mul, map_intCast]
        change (a : K) * L.subtype ((coefficientFieldPolynomial (k := ℚ) g).coeff s) = _
        rw [hcoeff]
      exact he ▸ ⟨u ⟨s, hs⟩, hu, rfl⟩
    have haK : (a : K) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hdiv := (T.map L.val).div_mem humap ((T.map L.val).algebraMap_mem (a : ℚ))
    have he : algebraMap ℚ K (a : ℚ) = (a : K) := map_intCast _ _
    rw [he, mul_div_cancel_left₀ _ haK] at hdiv
    exact hdiv

/-- In an algebraic ambient field, the same tuple generates the full algebra,
so it can be consumed by the small integral primitive-element theorem. -/
theorem scaled_component_coefficients_generate_algebra {σ K : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (g : MvPolynomial σ K) (a : ℤ) (ha : a ≠ 0) :
    Algebra.adjoin ℚ (Set.range (fun s : g.support =>
      (a : componentCoefficientField (k := ℚ) g) *
        (coefficientFieldPolynomial (k := ℚ) g).coeff s.val)) = ⊤ := by
  letI := componentCoefficientField_finite (k := ℚ) g
  exact (IntermediateField.adjoin_eq_top_iff).mp (scaled_component_coefficients_generate g a ha)

/-- Apply the separator theorem to the actual integral coefficients of an
actual geometric factor. No generating-tuple or integrality premise is added. -/
theorem actual_component_small_primitive (K : Type) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (m : MonomialOrder (Fin 2))
    (F : MvPolynomial (Fin 2) ℤ) (hF : F ≠ 0) (g : MvPolynomial (Fin 2) K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (Int.castRingHom K) F)) :
    ∃ w : g.support → ℕ,
      (∀ s, w s ≤ (Module.finrank ℚ (componentCoefficientField (k := ℚ) g))^2) ∧
      IsIntegral ℤ (∑ s : g.support, (w s : componentCoefficientField (k := ℚ) g) *
        ((m.leadingCoeff F : ℤ) : componentCoefficientField (k := ℚ) g) *
          (coefficientFieldPolynomial (k := ℚ) g).coeff s.val) ∧
      IntermediateField.adjoin ℚ {∑ s : g.support,
        (w s : componentCoefficientField (k := ℚ) g) *
          ((m.leadingCoeff F : ℤ) : componentCoefficientField (k := ℚ) g) *
            (coefficientFieldPolynomial (k := ℚ) g).coeff s.val} = ⊤ := by
  classical
  let L := componentCoefficientField (k := ℚ) g
  letI := componentCoefficientField_finite (k := ℚ) g
  letI : NumberField L := {}
  have ha : m.leadingCoeff F ≠ 0 := m.leadingCoeff_ne_zero_iff.mpr hF
  let u (s : g.support) : L := ((m.leadingCoeff F : ℤ) : L) *
    (coefficientFieldPolynomial (k := ℚ) g).coeff s.val
  let e : g.support ≃ Fin (Fintype.card g.support) := Fintype.equivFin _
  let v (j : Fin (Fintype.card g.support)) : L := u (e.symm j)
  have hrange : Set.range v = Set.range u := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨e.symm j, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨e s, by simp [v]⟩
  have hvgen : Algebra.adjoin ℚ (Set.range v) = ⊤ := by
    rw [hrange]
    exact scaled_component_coefficients_generate_algebra g (m.leadingCoeff F) ha
  have hvint : ∀ j, IsIntegral ℤ (v j) := fun j =>
    actual_component_coefficientField_integral m F hF g hg (e.symm j).val
  obtain ⟨w, hw, hint, hprim⟩ := exists_small_integral_primitive L (Fintype.card g.support) v hvgen hvint
  let W (s : g.support) := w (e s)
  have hsum : (∑ s : g.support, (W s : L) * ((m.leadingCoeff F : ℤ) : L) *
      (coefficientFieldPolynomial (k := ℚ) g).coeff s.val) =
      ∑ j : Fin (Fintype.card g.support), (w j : L) * v j := by
    exact Fintype.sum_equiv e _ _ (fun s => by simp [W, v, u, mul_assoc])
  refine ⟨W, fun s => hw (e s), ?_, ?_⟩
  · rw [hsum]
    exact hint
  · rw [hsum]
    exact hprim

/-- The actual bivariate coefficient tuple has at most (d+1)^2 entries. -/
theorem bivariate_support_card_le {K : Type*} [CommSemiring K] (g : MvPolynomial (Fin 2) K) :
    g.support.card ≤ (g.totalDegree + 1)^2 := by
  classical
  let A := Finset.range (g.totalDegree + 1) ×ˢ Finset.range (g.totalDegree + 1)
  let e (s : Fin 2 →₀ ℕ) := (s 0, s 1)
  have hinj : Function.Injective e := by
    intro s t he
    apply Finsupp.ext
    intro i
    fin_cases i
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  have hmem : ∀ s ∈ g.support, e s ∈ A := by
    intro s hs
    have hd : s 0 + s 1 ≤ g.totalDegree := by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using (MvPolynomial.le_totalDegree hs)
    change (s 0, s 1) ∈ Finset.range (g.totalDegree+1) ×ˢ Finset.range (g.totalDegree+1)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  calc
    g.support.card ≤ A.card := Finset.card_le_card_of_injOn e hmem hinj.injOn
    _ = (g.totalDegree+1)^2 := by simp [A, pow_two]

/-- For an actual component of a degree-d polynomial, the coefficient tuple
length has the exact quadratic budget used in the manuscript. -/
theorem actual_component_support_card_le {K : Type*} [Field K]
    (m : MonomialOrder (Fin 2)) (F g : MvPolynomial (Fin 2) K) (hF : F ≠ 0)
    (hg : g ∈ normalizedComponentSet m F) :
    g.support.card ≤ (F.totalDegree+1)^2 := by
  exact (bivariate_support_card_le g).trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hg.2.2 hF) 1) 2)

end Hilbert326.Revised
