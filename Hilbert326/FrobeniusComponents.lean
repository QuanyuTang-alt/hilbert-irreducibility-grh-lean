module

public import Hilbert326.ComponentGalois
public import Hilbert326.FrobeniusRoots

/-! Frobenius on the actual normalized component set and rational points.
Point-count estimates and effective geometric reduction are separate tasks. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial

/-- The actual Frobenius automorphism permutes normalized absolute factors
of a polynomial over the prime field. -/
theorem normalizedComponentSet_frobenius_iff {σ k : Type*}
    (p : ℕ) [Fact p.Prime] [Field k] [Algebra (ZMod p) k]
    [Algebra.IsAlgebraic (ZMod p) k] (m : MonomialOrder σ)
    (F : MvPolynomial σ (ZMod p)) (g : MvPolynomial σ k) :
    MvPolynomial.map (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k).toRingHom g ∈
      normalizedComponentSet m (MvPolynomial.map (algebraMap (ZMod p) k) F) ↔
    g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap (ZMod p) k) F) := by
  exact normalizedComponentSet_map_iff m F
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k) g

/-- A normalized component is fixed by coefficient Frobenius exactly when
it is a polynomial over the prime field. -/
theorem component_frobenius_fixed_iff_descent {σ k : Type*}
    (p : ℕ) (hp : p.Prime) [Field k] [Algebra (ZMod p) k]
    [Algebra.IsAlgebraic (ZMod p) k] (g : MvPolynomial σ k) :
    letI : Fact p.Prime := ⟨hp⟩
    MvPolynomial.map (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k).toRingHom g = g ↔
      ∃ h : MvPolynomial σ (ZMod p), MvPolynomial.map (algebraMap (ZMod p) k) h = g := by
  letI : Fact p.Prime := ⟨hp⟩
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k
  constructor
  · intro hg
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨s, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    have H := congrArg (fun f : MvPolynomial σ k => f.coeff s) hg
    rw [MvPolynomial.coeff_map] at H
    have Hc : τ (g.coeff s) = g.coeff s := H
    have hpow : (g.coeff s)^p = g.coeff s := by
      simpa only [τ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using Hc
    letI : CharP k p := charP_of_injective_algebraMap' (ZMod p) p
    have hm := (Subfield.mem_bot_iff_pow_eq_self k p).mpr hpow
    rw [Subfield.bot_eq_of_zmod_algebra p] at hm
    exact hm
  · rintro ⟨h, rfl⟩
    rw [MvPolynomial.map_map]
    have he : τ.toRingHom.comp (algebraMap (ZMod p) k) = algebraMap (ZMod p) k := by
      ext c
      exact τ.commutes c
    rw [he]

/-- Evaluation at a rational point commutes with any ground-field
coefficient automorphism. -/
theorem component_map_eval_rational {σ k K : Type*} [Field k] [Field K] [Algebra k K]
    (τ : K ≃ₐ[k] K) (g : MvPolynomial σ K) (z : σ → k) :
    MvPolynomial.eval (fun i => algebraMap k K (z i)) (MvPolynomial.map τ.toRingHom g) =
      τ (MvPolynomial.eval (fun i => algebraMap k K (z i)) g) := by
  rw [← MvPolynomial.eval₂_eq_eval_map]
  have H := MvPolynomial.eval₂_comp_left τ.toRingHom (RingHom.id K)
    (fun i => algebraMap k K (z i)) g
  rw [RingHom.comp_id] at H
  have H' : τ (MvPolynomial.eval (fun i => algebraMap k K (z i)) g) =
      MvPolynomial.eval₂ τ.toRingHom (fun i => τ (algebraMap k K (z i))) g := H
  rw [H']
  congr 1
  funext i
  exact (τ.commutes (z i)).symm

/-- A rational point on a component not fixed by the coefficient action
lies in the intersection with a distinct actual component. -/
theorem rational_point_nonfixed_component_intersection {σ k K : Type*}
    [Field k] [Field K] [Algebra k K] (m : MonomialOrder σ)
    (F : MvPolynomial σ k) (τ : K ≃ₐ[k] K) (g : MvPolynomial σ K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F))
    (hne : MvPolynomial.map τ.toRingHom g ≠ g) (z : σ → k)
    (hz : MvPolynomial.eval (fun i => algebraMap k K (z i)) g = 0) :
    ∃ h ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F),
      h ≠ g ∧ MvPolynomial.eval (fun i => algebraMap k K (z i)) h = 0 := by
  refine ⟨MvPolynomial.map τ.toRingHom g,
    (normalizedComponentSet_map_iff m F τ g).mpr hg, hne, ?_⟩
  rw [component_map_eval_rational, hz, map_zero]

end Hilbert326.Revised
