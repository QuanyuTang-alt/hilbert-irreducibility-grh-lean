module

public import Hilbert326.AffineDegree

/-! A quadratic degree bound for the resultant used to discard specializations. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

private theorem det_degree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ[X]) (d : ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ d) : A.det.natDegree ≤ n*d := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have h := natDegree_prod_le (Finset.univ : Finset (Fin n)) (fun i => A (σ i) i)
  have hb : (∑ i : Fin n, (A (σ i) i).natDegree) ≤ n*d := by
    calc
      _ ≤ ∑ _ : Fin n, d := Finset.sum_le_sum fun i _ => hA _ _
      _ = _ := by simp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · rw [hσ, one_smul]; exact h.trans hb
  · rw [hσ, Units.neg_smul, one_smul, natDegree_neg]; exact h.trans hb

/-- The resultant in Y of a bivariate polynomial with its Y derivative. -/
@[expose] def fiberResultant (P : Bivariate) : ℤ[X] :=
  (asY P).resultant (asY P).derivative

/-- The Sylvester matrix has at most twice the total degree many rows, and
all entries have X-degree at most the total degree. -/
theorem fiberResultant_natDegree_le (P : Bivariate) :
    (fiberResultant P).natDegree ≤ 2 * P.totalDegree ^ 2 := by
  let f := asY P
  let d := P.totalDegree
  have hrow := (totalDegree_le_iff_row P d).mp le_rfl
  have hf (j : ℕ) : (f.coeff j).natDegree ≤ d := by
    by_cases hj : f.coeff j = 0
    · simp [hj]
    · have h := hrow j hj
      change j + (f.coeff j).natDegree ≤ d at h
      omega
  have hf' (j : ℕ) : (f.derivative.coeff j).natDegree ≤ d := by
    rw [coeff_derivative]
    exact natDegree_mul_le.trans (by simpa using hf (j+1))
  have hn : f.natDegree ≤ d := by
    by_cases hz : f = 0
    · simp [hz]
    · have h := hrow f.natDegree (by simpa [f] using leadingCoeff_ne_zero.mpr hz)
      omega
  have hm : f.derivative.natDegree ≤ d := (natDegree_derivative_le f).trans ((Nat.sub_le ..).trans hn)
  change ((f.sylvester f.derivative f.natDegree f.derivative.natDegree).det).natDegree ≤ 2*d^2
  refine (det_degree _ d (fun i j => ?_)).trans ?_
  · induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split_ifs <;> first | apply hf | apply hf' | simp
  · simpa [pow_two, Nat.mul_assoc] using Nat.mul_le_mul_right d (show f.natDegree + f.derivative.natDegree ≤ 2*d by omega)

/-- Generic irreducibility in characteristic zero makes the Y-resultant nonzero. -/
theorem fiberResultant_ne_zero (P : Bivariate) (hi : Irreducible (genericFiber P)) :
    fiberResultant P ≠ 0 := by
  let φ : ℤ[X] →+* RatFunc ℚ := (algebraMap (Polynomial ℚ) (RatFunc ℚ)).comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hφ : Function.Injective φ :=
    (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)).comp
      (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective)
  have he : ((asY P).derivative).map φ = (genericFiber P).derivative := by
    rw [← derivative_map]; rfl
  have h := Polynomial.resultant_map_map (asY P) (asY P).derivative
    (asY P).natDegree (asY P).derivative.natDegree φ
  rw [he] at h
  change (genericFiber P).resultant (genericFiber P).derivative
    (asY P).natDegree (asY P).derivative.natDegree = φ (fiberResultant P) at h
  have hd := natDegree_map_eq_of_injective hφ (asY P)
  change (genericFiber P).natDegree = _ at hd
  have hd' := natDegree_map_eq_of_injective hφ (asY P).derivative
  rw [he] at hd'
  rw [← hd, ← hd'] at h
  intro hz
  rw [hz, map_zero] at h
  exact (Polynomial.resultant_ne_zero _ _ hi.separable) h

/-- A nonvanishing leading coefficient and resultant ensure a degree-preserving,
separable specialization. -/
theorem separable_specialize (P : Bivariate) (t : ℤ)
    (hLc : (asY P).leadingCoeff.eval₂ (Int.castRingHom ℚ) (t : ℚ) ≠ 0)
    (hRes : (fiberResultant P).eval₂ (Int.castRingHom ℚ) (t : ℚ) ≠ 0) :
    (specialize P t).natDegree = yDegree P ∧ (specialize P t).Separable := by
  let φ := Polynomial.eval₂RingHom (Int.castRingHom ℚ) (t : ℚ)
  have hd := specialize_natDegree_eq P t hLc
  refine ⟨hd, ?_⟩
  have h := Polynomial.resultant_map_map (asY P) (asY P).derivative
    (asY P).natDegree (asY P).derivative.natDegree φ
  rw [← derivative_map] at h
  change (specialize P t).resultant (specialize P t).derivative
    (asY P).natDegree (asY P).derivative.natDegree =
    (fiberResultant P).eval₂ (Int.castRingHom ℚ) (t : ℚ) at h
  change (specialize P t).natDegree = (asY P).natDegree at hd
  have hd' : (specialize P t).derivative.natDegree = (asY P).derivative.natDegree := by
    rw [natDegree_derivative, natDegree_derivative, hd]
  rw [← hd, ← hd'] at h
  by_contra hc
  have hn : specialize P t ≠ 0 := by
    intro hz
    apply hLc
    have hz₀ := congrArg (fun f : ℚ[X] => f.coeff (asY P).natDegree) hz
    simpa only [specialize, coeff_map, coeff_natDegree, coeff_zero, coe_eval₂RingHom] using hz₀
  exact hRes (h.symm.trans (resultant_eq_zero_iff.mpr ⟨Or.inl hn, hc⟩))

end Hilbert326.Revised
