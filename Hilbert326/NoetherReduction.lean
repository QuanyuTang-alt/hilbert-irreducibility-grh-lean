module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.ByContra

/-! Transfer the integral polynomial identities of a Noether form
to coefficient fields of any characteristic. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial

/-- An identity in integer coefficient variables remains true after substituting
any coefficients, including in positive characteristic. -/
theorem integralCoefficientForm_vanishes_of_specializations {ι τ σ : Type*}
    (Φ : MvPolynomial ι ℤ) (m : ι → σ →₀ ℕ)
    (G : MvPolynomial σ (MvPolynomial τ ℤ))
    (h : ∀ z : τ → ℤ, Φ.eval (fun i => (G.map (eval z)).coeff (m i)) = 0)
    (R : Type*) [CommRing R] (r : τ → R) :
    Φ.eval₂ (Int.castRingHom R)
      (fun i => (G.map (eval₂Hom (Int.castRingHom R) r)).coeff (m i)) = 0 := by
  let H := Φ.bind₁ (fun i => G.coeff (m i))
  have hH : H = 0 := by
    apply MvPolynomial.funext
    intro z
    change (eval z) (Φ.bind₁ (fun i => G.coeff (m i))) = 0
    rw [show eval z = eval₂Hom (RingHom.id ℤ) z by rfl, eval₂Hom_bind₁]
    simpa only [eval, coeff_map] using h z
  have hR := congrArg (eval₂Hom (Int.castRingHom R) r) hH
  simpa only [H, eval₂Hom_bind₁, coeff_map, map_zero, coe_eval₂Hom] using hR

private def universalCoefficients {σ τ : Type*} (S : Finset (σ →₀ ℕ)) (v : (σ →₀ ℕ) → τ) :
    MvPolynomial σ (MvPolynomial τ ℤ) :=
  ∑ α ∈ S, monomial α (X (v α))

private theorem universalCoefficients_specialize {σ τ R : Type*} [CommRing R]
    (S : Finset (σ →₀ ℕ)) (v : (σ →₀ ℕ) → τ) (r : τ → R) :
    (universalCoefficients S v).map (eval₂Hom (Int.castRingHom R) r) =
      ∑ α ∈ S, monomial α (r (v α)) := by
  simp [universalCoefficients, map_sum, map_monomial]

private theorem supportedDegreeBound {σ R : Type*} [CommRing R]
    (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R) (d : ℕ)
    (h : ∀ α ∈ S, α.sum (fun _ n => n) ≤ d) :
    (∑ α ∈ S, monomial α (c α)).totalDegree ≤ d := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro α hα
  apply h α
  by_contra hn
  have hz : (∑ β ∈ S, monomial β (c β)).coeff α = 0 := by
    simp only [coeff_sum, coeff_monomial]
    apply Finset.sum_eq_zero
    intro β hβ
    simp [show β ≠ α from fun he => hn (he ▸ hβ)]
  exact (mem_support_iff.mp hα) hz

/-- The degree-drop identity of an integer form is independent of characteristic. -/
theorem integralCoefficientForm_vanishes_of_degree_lt {ι σ R : Type*} [CommRing R]
    (Φ : MvPolynomial ι ℤ) (m : ι → σ →₀ ℕ) {e : ℕ}
    (h : ∀ F : MvPolynomial σ ℤ, F.totalDegree < e → Φ.eval (fun i => F.coeff (m i)) = 0)
    (F : MvPolynomial σ R) (hF : F.totalDegree < e) :
    Φ.eval₂ (Int.castRingHom R) (fun i => F.coeff (m i)) = 0 := by
  classical
  let G := universalCoefficients F.support id
  have hZ (z : (σ →₀ ℕ) → ℤ) :
      Φ.eval (fun i => (G.map (eval z)).coeff (m i)) = 0 := by
    apply h
    rw [show eval z = eval₂Hom (Int.castRingHom ℤ) z by rfl, universalCoefficients_specialize]
    exact (supportedDegreeBound F.support z F.totalDegree
      (fun α hα => le_totalDegree hα)).trans_lt hF
  have H := integralCoefficientForm_vanishes_of_specializations Φ m G hZ R F.coeff
  rw [show G.map (eval₂Hom (Int.castRingHom R) F.coeff) = F by
    rw [universalCoefficients_specialize]
    exact F.as_sum.symm] at H
  exact H

/-- An integer coefficient identity on products with the given degree bounds
vanishes on the corresponding products over every coefficient ring. -/
theorem integralCoefficientForm_vanishes_of_product {ι σ R : Type*} [CommRing R]
    (Φ : MvPolynomial ι ℤ) (m : ι → σ →₀ ℕ) {a b : ℕ}
    (h : ∀ U V : MvPolynomial σ ℤ, U.totalDegree ≤ a → V.totalDegree ≤ b →
      Φ.eval (fun i => (U * V).coeff (m i)) = 0)
    (U V : MvPolynomial σ R) (hU : U.totalDegree ≤ a) (hV : V.totalDegree ≤ b) :
    Φ.eval₂ (Int.castRingHom R) (fun i => (U * V).coeff (m i)) = 0 := by
  classical
  let A := universalCoefficients U.support (τ := (σ →₀ ℕ) ⊕ (σ →₀ ℕ)) Sum.inl
  let B := universalCoefficients V.support (τ := (σ →₀ ℕ) ⊕ (σ →₀ ℕ)) Sum.inr
  have hZ (z : (σ →₀ ℕ) ⊕ (σ →₀ ℕ) → ℤ) :
      Φ.eval (fun i => ((A * B).map (eval z)).coeff (m i)) = 0 := by
    rw [map_mul]
    apply h
    · rw [show eval z = eval₂Hom (Int.castRingHom ℤ) z by rfl, universalCoefficients_specialize]
      exact (supportedDegreeBound U.support _ U.totalDegree (fun _ hα => le_totalDegree hα)).trans hU
    · rw [show eval z = eval₂Hom (Int.castRingHom ℤ) z by rfl, universalCoefficients_specialize]
      exact (supportedDegreeBound V.support _ V.totalDegree (fun _ hα => le_totalDegree hα)).trans hV
  let r := Sum.elim U.coeff V.coeff
  have H := integralCoefficientForm_vanishes_of_specializations Φ m (A * B) hZ R r
  rw [map_mul,
    show A.map (eval₂Hom (Int.castRingHom R) r) = U by
      rw [universalCoefficients_specialize]
      exact U.as_sum.symm,
    show B.map (eval₂Hom (Int.castRingHom R) r) = V by
      rw [universalCoefficients_specialize]
      exact V.as_sum.symm] at H
  exact H

/-- The one-sided Noether criterion in every characteristic, obtained from the
two integer coefficient identities. The form itself is an input here. -/
theorem degree_and_irreducible_of_integralCoefficientForm_ne_zero
    {ι σ k : Type*} [Field k] (Φ : MvPolynomial ι ℤ) (m : ι → σ →₀ ℕ)
    {e : ℕ} (he : 0 < e)
    (hlow : ∀ F : MvPolynomial σ ℤ, F.totalDegree < e → Φ.eval (fun i => F.coeff (m i)) = 0)
    (hfactor : ∀ U V : MvPolynomial σ ℤ, 0 < U.totalDegree → 0 < V.totalDegree →
      (U * V).totalDegree ≤ e → Φ.eval (fun i => (U * V).coeff (m i)) = 0)
    (F : MvPolynomial σ k) (hF : F.totalDegree ≤ e)
    (hnon : Φ.eval₂ (Int.castRingHom k) (fun i => F.coeff (m i)) ≠ 0) :
    F.totalDegree = e ∧ Irreducible F := by
  have hd : F.totalDegree = e := by
    refine le_antisymm hF (le_of_not_gt fun hlt => hnon ?_)
    exact integralCoefficientForm_vanishes_of_degree_lt Φ m hlow F hlt
  have hnF : F ≠ 0 := by
    intro hz
    rw [hz, totalDegree_zero] at hd
    omega
  refine ⟨hd, ⟨?_, ?_⟩⟩
  · intro hu
    have hz := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    omega
  · intro U V huv
    by_contra! hn
    have hu : U ≠ 0 := by
      intro hz
      exact hnF (by simp [huv, hz])
    have hv : V ≠ 0 := by
      intro hz
      exact hnF (by simp [huv, hz])
    have pos (W : MvPolynomial σ k) (hne : W ≠ 0) (hnunit : ¬ IsUnit W) :
        0 < W.totalDegree := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hC := totalDegree_eq_zero_iff_eq_C.mp hz
      have hc : W.coeff 0 ≠ 0 := fun hcz => hne (by rw [hC, hcz, map_zero])
      exact hnunit (hC.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C)
    have hUd := pos U hu hn.1
    have hVd := pos V hv hn.2
    have hsum : U.totalDegree + V.totalDegree = e := by
      rw [← totalDegree_mul_of_isDomain hu hv, ← huv, hd]
    have hZ (A B : MvPolynomial σ ℤ)
        (hA : A.totalDegree ≤ U.totalDegree) (hB : B.totalDegree ≤ V.totalDegree) :
        Φ.eval (fun i => (A * B).coeff (m i)) = 0 := by
      have hAB := totalDegree_mul A B
      by_cases hpos : 0 < A.totalDegree ∧ 0 < B.totalDegree
      · exact hfactor A B hpos.1 hpos.2 (by omega)
      · exact hlow (A * B) (by omega)
    have hz := integralCoefficientForm_vanishes_of_product Φ m hZ U V le_rfl le_rfl
    apply hnon
    rwa [huv]

/-- Nonvanishing of the integer form certifies irreducibility after
every field extension. -/
theorem absolute_of_integralCoefficientForm_ne_zero
    {ι σ k : Type*} [Field k] (Φ : MvPolynomial ι ℤ) (m : ι → σ →₀ ℕ)
    {e : ℕ} (he : 0 < e)
    (hlow : ∀ F : MvPolynomial σ ℤ, F.totalDegree < e → Φ.eval (fun i => F.coeff (m i)) = 0)
    (hfactor : ∀ U V : MvPolynomial σ ℤ, 0 < U.totalDegree → 0 < V.totalDegree →
      (U * V).totalDegree ≤ e → Φ.eval (fun i => (U * V).coeff (m i)) = 0)
    (F : MvPolynomial σ k) (hF : F.totalDegree ≤ e)
    (hnon : Φ.eval₂ (Int.castRingHom k) (fun i => F.coeff (m i)) ≠ 0)
    (K : Type*) [Field K] [Algebra k K] :
    Irreducible (F.map (algebraMap k K)) := by
  let φ := algebraMap k K
  have hdeg : (F.map φ).totalDegree = F.totalDegree := by
    simp only [MvPolynomial.totalDegree, support_map_of_injective F φ.injective]
  have hn : Φ.eval₂ (Int.castRingHom K) (fun i => (F.map φ).coeff (m i)) ≠ 0 := by
    have hcast : φ.comp (Int.castRingHom k) = Int.castRingHom K := Subsingleton.elim _ _
    have heval : φ (Φ.eval₂ (Int.castRingHom k) (fun i => F.coeff (m i))) =
        Φ.eval₂ (Int.castRingHom K) (fun i => (F.map φ).coeff (m i)) := by
      rw [eval₂_comp_left, hcast]
      simp only [coeff_map]
      rfl
    rw [← heval]
    exact fun hz => hnon (φ.injective (hz.trans (map_zero φ).symm))
  exact (degree_and_irreducible_of_integralCoefficientForm_ne_zero
    Φ m he hlow hfactor _ (hdeg.trans_le hF) hn).2

end Hilbert326.Revised
