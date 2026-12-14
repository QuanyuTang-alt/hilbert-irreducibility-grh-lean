module

public import Hilbert326.PrimitiveResidue
public import Hilbert326.FrobeniusRoots

/-! Actual residue maps of the component field to arbitrary residue
extensions, constructed uniquely from roots of its integral primitive element. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial
open scoped NumberField

/-- Roots over any field are the maps of the actual integral polynomial quotient. -/
def intRootFieldEquiv (k : Type*) [Field k] (f : ℤ[X]) :
    {r : k // f.eval₂ (Int.castRingHom k) r = 0} ≃ (AdjoinRoot f →+* k) := by
  let toHom (r : {r : k // f.eval₂ (Int.castRingHom k) r = 0}) :=
    AdjoinRoot.lift (Int.castRingHom k) r.val r.prop
  have hroot (r : {r : k // f.eval₂ (Int.castRingHom k) r = 0}) :
      toHom r (AdjoinRoot.root f) = r.val := AdjoinRoot.lift_root _
  refine Equiv.ofBijective toHom ⟨?_, ?_⟩
  · intro s t h
    exact Subtype.ext ((hroot s).symm.trans
      ((congrArg (fun g => g (AdjoinRoot.root f)) h).trans (hroot t)))
  · intro g
    have hc : g.comp (AdjoinRoot.of f) = Int.castRingHom k := Subsingleton.elim _ _
    have he (P : ℤ[X]) : g (AdjoinRoot.mk f P) =
        P.eval₂ (Int.castRingHom k) (g (AdjoinRoot.root f)) := by
      rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq, hom_eval₂, hc]
    have hr : f.eval₂ (Int.castRingHom k) (g (AdjoinRoot.root f)) = 0 := by
      rw [← he, AdjoinRoot.mk_self, map_zero]
    refine ⟨⟨_, hr⟩, RingHom.ext fun x => ?_⟩
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [he]
    exact AdjoinRoot.lift_mk _ _

/-- The actual integral order has one p-coprime denominator for the full
actual ring of integers at every prime outside its minimal-polynomial discriminant. -/
theorem primitiveOrder_primeTo_denominator (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr) :
    ∃ w : ℤ, (w : ZMod p) ≠ 0 ∧ ∀ x : 𝓞 K,
      ∃ y : AdjoinRoot (minpoly ℤ α), primitiveOrderMap K α hint y = (w : 𝓞 K)*x := by
  let q := minpoly ℤ α
  have hq : q.Monic := minpoly.monic hint
  have hbad' : ¬ (p : ℤ) ∣ q.leadingCoeff*q.discr := by simpa only [hq.leadingCoeff, one_mul] using hbad
  have hsep := (separable_mod_prime_of_not_dvd q (minpoly.natDegree_pos hint) p hp hbad').2
  let i := primitiveOrderMap K α hint
  have hi := primitiveOrderMap_injective K α hint
  obtain ⟨z, hz, hzi⟩ := uniform_order_denominator (NumberField.RingOfIntegers.basis K) i
    (primitiveOrderMap_denominator K α hint hprim)
  have hcancel : ∀ {x y : 𝓞 K}, (p : 𝓞 K)*x = (p : 𝓞 K)*y → x = y := by
    intro x y he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) he
  exact exists_primeTo_annihilator i hi p hp
    (integralQuotientMod_reduced q p hp hsep) NumberField.RingOfIntegers.isIntegral hcancel z hz hzi

/-- At every good prime there is an actual bijection between roots of the
actual primitive minimal polynomial over an extension and maps from 𝓞K. -/
def primitiveRootFieldResidueEquiv (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p] :
    {r : k // (minpoly ℤ α).eval₂ (Int.castRingHom k) r = 0} ≃ (𝓞 K →+* k) := by
  classical
  let H := primitiveOrder_primeTo_denominator K α hint hprim p hp hbad
  let w := H.choose
  have hw : (w : ZMod p) ≠ 0 := H.choose_spec.1
  have hwi : ∀ x : 𝓞 K, ∃ y : AdjoinRoot (minpoly ℤ α),
      primitiveOrderMap K α hint y = (w : 𝓞 K)*x := H.choose_spec.2
  have hwk : (w : k) ≠ 0 := by
    intro H
    apply hw
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd w p).mpr ((CharP.intCast_eq_zero_iff k p w).mp H)
  exact (intRootFieldEquiv k (minpoly ℤ α)).trans
    (residueHomEquivOfDenominator (primitiveOrderMap K α hint)
      (primitiveOrderMap_injective K α hint) k w hwk hwi).symm

/-- The constructed root-to-residue-map bijection sends the actual primitive
element to the input root, not merely to an arbitrary residue map. -/
theorem primitiveRootFieldResidueEquiv_eval (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p]
    (r : {r : k // (minpoly ℤ α).eval₂ (Int.castRingHom k) r = 0}) :
    primitiveRootFieldResidueEquiv K α hint hprim p hp hbad k r
      (⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩ : 𝓞 K) = r.val := by
  classical
  let H := primitiveOrder_primeTo_denominator K α hint hprim p hp hbad
  let w := H.choose
  have hwk : (w : k) ≠ 0 := by
    intro hz
    exact H.choose_spec.1 ((ZMod.intCast_zmod_eq_zero_iff_dvd w p).mpr
      ((CharP.intCast_eq_zero_iff k p w).mp hz))
  let e := residueHomEquivOfDenominator (primitiveOrderMap K α hint)
    (primitiveOrderMap_injective K α hint) k w hwk H.choose_spec.2
  have he := e.apply_symm_apply (intRootFieldEquiv k (minpoly ℤ α) r)
  have hc : (e.symm (intRootFieldEquiv k (minpoly ℤ α) r)).comp (primitiveOrderMap K α hint) =
      intRootFieldEquiv k (minpoly ℤ α) r := he
  have hv := RingHom.congr_fun hc (AdjoinRoot.root (minpoly ℤ α))
  have hroot : primitiveOrderMap K α hint (AdjoinRoot.root (minpoly ℤ α)) =
      (⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩ : 𝓞 K) := by
    apply NumberField.RingOfIntegers.coe_injective
    change (primitiveOrderMap K α hint (AdjoinRoot.root (minpoly ℤ α)) : K) = α
    have H' := primitiveOrderMap_eval K α hint (Polynomial.X : ℤ[X])
    simpa only [AdjoinRoot.mk_X, Polynomial.aeval_X] using H'
  change e.symm (intRootFieldEquiv k (minpoly ℤ α) r)
    (primitiveOrderMap K α hint (AdjoinRoot.root (minpoly ℤ α))) =
      intRootFieldEquiv k (minpoly ℤ α) r (AdjoinRoot.root (minpoly ℤ α)) at hv
  rw [hroot] at hv
  have hr : intRootFieldEquiv k (minpoly ℤ α) r (AdjoinRoot.root (minpoly ℤ α)) = r.val := by
    change AdjoinRoot.lift (Int.castRingHom k) r.val r.prop
      (AdjoinRoot.root (minpoly ℤ α)) = r.val
    exact AdjoinRoot.lift_root r.prop
  change e.symm (intRootFieldEquiv k (minpoly ℤ α) r)
    (⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩ : 𝓞 K) = r.val
  exact hv.trans hr

/-- At a good prime, two actual residue maps agree as soon as they agree
on the actual integral primitive element. -/
theorem primitive_residue_map_eq_of_eval_eq (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p] (ρ τ : 𝓞 K →+* k)
    (he : ρ (⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩ : 𝓞 K) =
      τ (⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩ : 𝓞 K)) : ρ = τ := by
  let e := primitiveRootFieldResidueEquiv K α hint hprim p hp hbad k
  have hρ := primitiveRootFieldResidueEquiv_eval K α hint hprim p hp hbad k (e.symm ρ)
  have hτ := primitiveRootFieldResidueEquiv_eval K α hint hprim p hp hbad k (e.symm τ)
  change e (e.symm ρ) _ = (e.symm ρ).val at hρ
  change e (e.symm τ) _ = (e.symm τ).val at hτ
  rw [e.apply_symm_apply] at hρ hτ
  have hr : e.symm ρ = e.symm τ := Subtype.ext (hρ.symm.trans (he.trans hτ))
  exact e.symm.injective hr

/-- The actual residue-map Frobenius permutation agrees with Frobenius on
the actual primitive minimal-polynomial roots, including all coefficients. -/
theorem primitive_residue_frobenius_fixed_iff (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p] (ρ : 𝓞 K →+* k) :
    letI : Fact p.Prime := ⟨hp⟩
    (frobenius k p).comp ρ = ρ ↔
      (ρ (⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩ : 𝓞 K))^p =
        ρ (⟨α, (mem_integralClosure_iff ℤ K).mpr hint⟩ : 𝓞 K) := by
  letI : Fact p.Prime := ⟨hp⟩
  constructor
  · intro H
    exact RingHom.congr_fun H _
  · intro H
    apply primitive_residue_map_eq_of_eval_eq K α hint hprim p hp hbad k
    exact H

/-- The actual Frobenius-fixed residue maps of the actual coefficient
field are counted by its actual norm-p ideals. -/
theorem primitive_residue_frobeniusFixed_card (K : Type) [Field K] [NumberField K]
    (α : K) (hint : IsIntegral ℤ α) (hprim : IntermediateField.adjoin ℚ {α} = ⊤)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ (minpoly ℤ α).discr)
    (k : Type*) [Field k] [CharP k p] :
    letI : Fact p.Prime := ⟨hp⟩
    Nat.card {ρ : 𝓞 K →+* k // (frobenius k p).comp ρ = ρ} =
      Hilbert326.degreeOneCount K p := by
  letI : Fact p.Prime := ⟨hp⟩
  let e := primitiveRootFieldResidueEquiv K α hint hprim p hp hbad k
  let E := e.subtypeEquiv (p := fun r => r.val^p = r.val)
    (q := fun ρ => (frobenius k p).comp ρ = ρ) (by
      intro r
      rw [primitive_residue_frobenius_fixed_iff K α hint hprim p hp hbad k]
      rw [primitiveRootFieldResidueEquiv_eval K α hint hprim p hp hbad k r])
  let E' := Equiv.subtypeSubtypeEquivSubtypeInter
    (fun x : k => (minpoly ℤ α).eval₂ (Int.castRingHom k) x = 0) (fun x => x^p = x)
  calc
    _ = Nat.card {r : {r : k // (minpoly ℤ α).eval₂ (Int.castRingHom k) r = 0} // r.val^p = r.val} :=
      (Nat.card_congr E).symm
    _ = Nat.card {x : k // (minpoly ℤ α).eval₂ (Int.castRingHom k) x = 0 ∧ x^p = x} :=
      Nat.card_congr E'
    _ = _ := primitive_minpoly_frobeniusFixed_card K α hint hprim p hp hbad k

end Hilbert326.Revised
