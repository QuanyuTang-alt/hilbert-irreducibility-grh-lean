module

public import Hilbert326.GoodReduction

/-! Integral normalization preserves the actual roots over every field in which
the original leading coefficient is invertible. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial

/-- Scaling a root by the leading coefficient gives a bijection between the
roots of the original polynomial and those of its integral normalization. -/
def integralNormalizationRootEquiv {K : Type*} [Field K] (f : ℤ[X])
    (hn : 0 < f.natDegree) (φ : ℤ →+* K) (hb : φ f.leadingCoeff ≠ 0) :
    {x : K // f.eval₂ φ x = 0} ≃ {x : K // f.integralNormalization.eval₂ φ x = 0} := by
  let e := Equiv.mulLeft₀ (φ f.leadingCoeff) hb
  apply Equiv.subtypeEquiv e
  intro x
  change f.eval₂ φ x = 0 ↔ f.integralNormalization.eval₂ φ (φ f.leadingCoeff * x) = 0
  rw [integralNormalization_eval₂_leadingCoeff_mul hn φ x, mul_eq_zero]
  simp only [pow_ne_zero _ hb, false_or]

/-- At every good rational prime the original and monic integral models have
the same number of distinct roots; no bound on the height of the monic model is used. -/
theorem goodPrime_normalization_rootCard (f : ℤ[X]) (hn : 0 < f.natDegree)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ f.leadingCoeff * f.discr) :
    Nat.card {x : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) x = 0} =
      Nat.card {x : ZMod p // f.integralNormalization.eval₂ (Int.castRingHom (ZMod p)) x = 0} := by
  letI : Fact p.Prime := ⟨hp⟩
  apply Nat.card_congr (integralNormalizationRootEquiv f hn (Int.castRingHom (ZMod p)) ?_)
  intro h
  apply hbad
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (↑(f.leadingCoeff * f.discr) : ZMod p) = 0
  rw [Int.cast_mul]
  change (↑f.leadingCoeff : ZMod p) = 0 at h
  rw [h, zero_mul]

/-- Over a field where the leading coefficient is invertible, integral
normalization changes the algebra generator but not the quotient algebra. -/
def integralNormalizationAlgEquiv {K : Type*} [Field K] (f : ℤ[X])
    (hn : 0 < f.natDegree) (φ : ℤ →+* K) (hb : φ f.leadingCoeff ≠ 0) :
    AdjoinRoot (f.map φ) ≃ₐ[K] AdjoinRoot (f.integralNormalization.map φ) := by
  let g := f.map φ
  let h := f.integralNormalization.map φ
  let b := φ f.leadingCoeff
  let A := AdjoinRoot g
  let B := AdjoinRoot h
  have hAB : g.aeval ((b⁻¹ : K) • AdjoinRoot.root h) = 0 := by
    let ψ := (algebraMap K B).comp φ
    let x : B := (b⁻¹ : K) • AdjoinRoot.root h
    have hx : ψ f.leadingCoeff * x = AdjoinRoot.root h := by
      dsimp only [ψ, x, RingHom.comp_apply]
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
    have he := integralNormalization_eval₂_leadingCoeff_mul hn ψ x
    rw [hx] at he
    have hh : f.integralNormalization.eval₂ ψ (AdjoinRoot.root h) = 0 := by
      rw [← eval₂_map]
      exact AdjoinRoot.eval₂_root h
    rw [hh] at he
    have hψ : IsUnit (ψ f.leadingCoeff) :=
      (isUnit_iff_ne_zero.mpr hb).map (algebraMap K B)
    have hz := (hψ.pow (f.natDegree - 1)).mul_left_cancel
      (he.symm.trans (mul_zero _).symm)
    rw [aeval_def, eval₂_map]
    exact hz
  have hBA : h.aeval (b • AdjoinRoot.root g) = 0 := by
    let ψ := (algebraMap K A).comp φ
    rw [aeval_def, eval₂_map]
    change f.integralNormalization.eval₂ ψ (b • AdjoinRoot.root g) = 0
    rw [Algebra.smul_def]
    change f.integralNormalization.eval₂ ψ (ψ f.leadingCoeff * AdjoinRoot.root g) = 0
    rw [integralNormalization_eval₂_leadingCoeff_mul hn, ← eval₂_map]
    change ψ f.leadingCoeff ^ (f.natDegree - 1) *
      g.eval₂ (AdjoinRoot.of g) (AdjoinRoot.root g) = 0
    rw [AdjoinRoot.eval₂_root, mul_zero]
  let u := AdjoinRoot.liftAlgHom g (Algebra.ofId K B) (b⁻¹ • AdjoinRoot.root h) hAB
  let v := AdjoinRoot.liftAlgHom h (Algebra.ofId K A) (b • AdjoinRoot.root g) hBA
  have hu : u (AdjoinRoot.root g) = b⁻¹ • AdjoinRoot.root h :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hv : v (AdjoinRoot.root h) = b • AdjoinRoot.root g :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  refine AlgEquiv.ofAlgHom u v ?_ ?_
  · apply AdjoinRoot.algHom_ext
    change u (v (AdjoinRoot.root h)) = AdjoinRoot.root h
    rw [hv, map_smul, hu, smul_smul, mul_inv_cancel₀ hb, one_smul]
  · apply AdjoinRoot.algHom_ext
    change v (u (AdjoinRoot.root g)) = AdjoinRoot.root g
    rw [hu, map_smul, hv, smul_smul, inv_mul_cancel₀ hb, one_smul]

end Hilbert326.Revised
