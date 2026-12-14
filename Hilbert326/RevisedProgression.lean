module

public import Hilbert326.Revised

/-! The integer affine substitution in the progression corollary. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

/-- The coordinate identification behind `asY`. -/
def asYEquiv : Bivariate ≃+* Polynomial (Polynomial ℤ) :=
  (MvPolynomial.finSuccEquiv ℤ 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingEquiv)

private theorem asY_apply_equiv (P : Bivariate) : asY P = asYEquiv P := rfl

/-- Change only X, by `X ↦ a + m X`. -/
def affine (P : Bivariate) (m a : ℤ) : Bivariate :=
  asYEquiv.symm ((asY P).map (Polynomial.compRingHom (C a + C m * X)))

theorem asY_affine (P : Bivariate) (m a : ℤ) :
    asY (affine P m a) = (asY P).map (Polynomial.compRingHom (C a + C m * X)) := by
  rw [asY_apply_equiv (affine P m a), affine, RingEquiv.apply_symm_apply]

theorem specialize_affine (P : Bivariate) (m a t : ℤ) :
    specialize (affine P m a) t = specialize P (a + m * t) := by
  rw [specialize, asY_affine, Polynomial.map_map]
  unfold specialize
  have hf : (Polynomial.eval₂RingHom (Int.castRingHom ℚ) (t : ℚ)).comp
      (Polynomial.compRingHom (C a + C m * X)) =
      Polynomial.eval₂RingHom (Int.castRingHom ℚ) ((a + m * t : ℤ) : ℚ) := by
    apply RingHom.ext
    intro q
    change (q.comp (C a + C m * X)).eval₂ (Int.castRingHom ℚ) (t : ℚ) =
      q.eval₂ (Int.castRingHom ℚ) ((a + m*t : ℤ) : ℚ)
    rw [Polynomial.eval₂_comp]
    simp
  rw [hf]

private theorem linear_natDegree (m a : ℤ) (hm : m ≠ 0) :
    (C a + C m * (X : ℤ[X])).natDegree = 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · refine natDegree_add_le_of_le (m := 1) (n := 1) ?_ ?_
    · simp
    · exact (natDegree_mul_le).trans (by simp)
  · rw [coeff_add, coeff_C, if_neg (by decide : (1 : ℕ) ≠ 0)]
    simpa using hm

theorem yDegree_affine (P : Bivariate) (m a : ℤ) (hm : m ≠ 0) :
    yDegree (affine P m a) = yDegree P := by
  unfold yDegree
  rw [asY_affine]
  apply Polynomial.natDegree_map_eq_of_injective
  apply (injective_iff_map_eq_zero _).2
  intro f hf
  change f.comp (C a + C m * X) = 0 at hf
  have h1 := congrArg Polynomial.natDegree hf
  rw [natDegree_comp, linear_natDegree m a hm, mul_one, natDegree_zero] at h1
  rw [eq_C_of_natDegree_eq_zero h1, C_comp, C_eq_zero] at hf
  rw [eq_C_of_natDegree_eq_zero h1, hf, C_0]

/-- The success predicate is exactly transported along the progression. -/
theorem good_affine_iff (P : Bivariate) (m a t : ℤ) (hm : m ≠ 0) :
    Good (affine P m a) t ↔ Good P (a + m*t) := by
  simp only [Good, specialize_affine, yDegree_affine P m a hm]

private def affineRatPoly (a m : ℚ) (hm : m ≠ 0) : ℚ[X] ≃+* ℚ[X] where
  toFun f := f.comp (C a + C m * X)
  invFun f := f.comp (C (-a / m) + C m⁻¹ * X)
  left_inv f := by
    change (f.comp (C a + C m * X)).comp (C (-a / m) + C m⁻¹ * X) = f
    rw [comp_assoc]
    have hh : (C a + C m * (X : ℚ[X])).comp (C (-a / m) + C m⁻¹ * X) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp, mul_add, ← C_mul, ← C_add, ← mul_assoc]
      have h1 : a + m * (-a / m) = 0 := by field_simp; ring
      rw [← add_assoc, ← C_add, h1, C_0, zero_add]
      simp [hm]
    rw [hh, comp_X]
  right_inv f := by
    change (f.comp (C (-a / m) + C m⁻¹ * X)).comp (C a + C m * X) = f
    rw [comp_assoc]
    have hh : (C (-a / m) + C m⁻¹ * (X : ℚ[X])).comp (C a + C m * X) = X := by
      simp only [add_comp, mul_comp, C_comp, X_comp, mul_add, ← C_mul, ← C_add, ← mul_assoc]
      have h1 : -a / m + m⁻¹ * a = 0 := by field_simp; ring
      rw [← add_assoc, ← C_add, h1, C_0, zero_add]
      simp [hm]
    rw [hh, comp_X]
  map_add' := fun _ _ => add_comp
  map_mul' := fun f g => mul_comp f g _

/-- The rational-function field change of variables preserves irreducibility. -/
theorem irreducible_genericFiber_affine (P : Bivariate) (m a : ℤ) (hm : m ≠ 0)
    (hi : Irreducible (genericFiber P)) : Irreducible (genericFiber (affine P m a)) := by
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  let e := affineRatPoly (a : ℚ) (m : ℚ) hmQ
  let E : RatFunc ℚ ≃+* RatFunc ℚ := IsFractionRing.ringEquivOfRingEquiv e
  have h : genericFiber (affine P m a) = (Polynomial.mapEquiv E) (genericFiber P) := by
    apply Polynomial.ext
    intro i
    unfold genericFiber
    rw [asY_affine]
    simp only [Polynomial.coeff_map, Polynomial.mapEquiv_apply, RingHom.comp_apply]
    change algebraMap ℚ[X] (RatFunc ℚ)
        (((asY P).coeff i |>.comp (C a + C m * X)).map (Int.castRingHom ℚ)) =
      E (algebraMap ℚ[X] (RatFunc ℚ) ((asY P).coeff i |>.map (Int.castRingHom ℚ)))
    calc
      _ = algebraMap ℚ[X] (RatFunc ℚ) (e ((asY P).coeff i |>.map (Int.castRingHom ℚ))) := by
        change algebraMap ℚ[X] (RatFunc ℚ)
          (((asY P).coeff i |>.comp (C a + C m * X)).map (Int.castRingHom ℚ)) =
          algebraMap ℚ[X] (RatFunc ℚ)
            (((asY P).coeff i |>.map (Int.castRingHom ℚ)).comp (C (a : ℚ) + C (m : ℚ) * X))
        rw [Polynomial.map_comp]
        simp
      _ = _ := (IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := RatFunc ℚ)
        (L := RatFunc ℚ) e ((asY P).coeff i |>.map (Int.castRingHom ℚ))).symm
  rw [h]
  exact hi.map (Polynomial.mapEquiv E)

/-- Assemble the progression corollary from the prime corollary and the two
remaining bounds on the transformed polynomial. This theorem is an implication,
not a proof of those bounds. -/
theorem progression_of_prime (hPrime : PrimeStatement)
    (hDegree : ∀ (P : Bivariate) (m a : ℕ), 1 ≤ m → a < m →
      (affine P (m : ℤ) (a : ℤ)).totalDegree = P.totalDegree)
    (hScale : ∃ K : ℝ, 0 < K ∧ ∀ (P : Bivariate) (m a : ℕ),
      0 < yDegree P → Irreducible (genericFiber P) → 1 ≤ m → a < m →
      primeScale P.totalDegree (complexity (affine P (m : ℤ) (a : ℤ))) ≤
        K * primeScale P.totalDegree (progressionComplexity P m)) : ProgressionStatement := by
  obtain ⟨C, hC, hP⟩ := hPrime
  obtain ⟨K, hK, hS⟩ := hScale
  refine ⟨C*K, mul_pos hC hK, ?_⟩
  intro P hy hi hgrh m a hm ha
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  let Q := affine P (m : ℤ) (a : ℤ)
  have hd : Q.totalDegree = P.totalDegree := hDegree P m a hm ha
  have hqY : 0 < yDegree Q := (yDegree_affine P m a hm').symm ▸ hy
  have hqI : Irreducible (genericFiber Q) := irreducible_genericFiber_affine P m a hm' hi
  have hqGRH : BoundedGRH Q.totalDegree := hd.symm ▸ hgrh
  obtain ⟨u, hu, hb, hg⟩ := hP Q hqY hqI hqGRH
  refine ⟨u, hu, ?_, (good_affine_iff P m a u hm').1 hg⟩
  rw [hd] at hb
  exact hb.trans ((mul_le_mul_of_nonneg_left (hS P m a hy hi hm ha) hC.le).trans_eq
    (by ring))

end Hilbert326.Revised
