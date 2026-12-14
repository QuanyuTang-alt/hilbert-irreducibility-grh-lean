module

public import Hilbert326.MonicReduction
public import Hilbert326.OrderSaturation
public import Hilbert326.OrderDenominators

/-! Good-prime roots of the original specialization, compared with the actual
number-field components of its rational quotient. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial Module
open scoped NumberField

private theorem integral_pi_of_finite {ι : Type*} [Fintype ι] {R : ι → Type*}
    [∀ j, CommRing (R j)] (x : ∀ j, R j) (hx : ∀ j, IsIntegral ℤ (x j)) :
    IsIntegral ℤ x := by
  classical
  choose Q hm he using hx
  refine ⟨∏ j, Q j, monic_prod_of_monic _ _ (fun j _ => hm j), ?_⟩
  change (∏ j, Q j).aeval x = 0
  funext j
  rw [aeval_pi_apply₂]
  exact eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _
    (Finset.dvd_prod_of_mem Q (Finset.mem_univ j)) (he j)

/-- The number of norm-p ideals of one actual rational component. -/
@[expose] def fiberDegreeOneCount (f : ℤ[X]) (hf : f ≠ 0) (I : MaximalSpectrum (fiberAlgebra f))
    (p : ℕ) : ℕ := by
  letI := fiberFieldField f I
  letI := fiberField_numberField f hf I
  exact Hilbert326.degreeOneCount (fiberField f I) p

set_option maxHeartbeats 1200000 in
/-- The distinct roots at a good prime are counted by all norm-p ideals of
all rational components, with no extra good-prime exclusions. -/
theorem goodPrime_rootCard_eq_fiberDegreeOne (f : ℤ[X]) (hn : 0 < f.natDegree)
    (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ f.leadingCoeff * f.discr) :
    Nat.card {x : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) x = 0} =
      ∑ᶠ I : MaximalSpectrum (fiberAlgebra f), fiberDegreeOneCount f
        (by intro he; simp [he] at hn) I p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hf : f ≠ 0 := by intro he; simp [he] at hn
  let q := f.integralNormalization
  have hq : q.Monic := monic_integralNormalization hf
  have hleadQ : (Int.castRingHom ℚ) f.leadingCoeff ≠ 0 :=
    Int.cast_injective.ne (leadingCoeff_ne_zero.mpr hf)
  have hleadP : (Int.castRingHom (ZMod p)) f.leadingCoeff ≠ 0 := by
    intro h
    apply hbad
    apply dvd_mul_of_dvd_left ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hsq : (q.map (Int.castRingHom (ZMod p))).Separable :=
    integralNormalization_separable f hn _ hleadP (separable_mod_prime_of_not_dvd f hn p hp hbad).2
  let η := MaximalSpectrum (fiberAlgebra f)
  letI := fiberAlgebra_artinian f hf
  letI : Fintype η := Fintype.ofFinite η
  let K := fiberField f
  let e₀ : fiberAlgebra f ≃+* (∀ j : η, K j) :=
    (fiberAlgebraEquiv f hf hs.squarefree).toRingEquiv
  letI (j : η) : Field (K j) := fiberFieldField f j
  letI (j : η) : NumberField (K j) := fiberField_numberField f hf j
  let B := ∀ j : η, 𝓞 (K j)
  let e : fiberAlgebra q ≃+* (∀ j : η, K j) :=
    (integralNormalizationAlgEquiv f hn _ hleadQ).symm.toRingEquiv.trans e₀
  let jB : B →+* (∀ j : η, K j) :=
    RingHom.pi (fun j => (algebraMap (𝓞 (K j)) (K j)).comp (Pi.evalRingHom _ j))
  have hjB : Function.Injective jB := by
    intro x y h
    funext j
    exact NumberField.RingOfIntegers.coe_injective (congrFun h j)
  let ev (j : η) : AdjoinRoot q →+* K j :=
    (Pi.evalRingHom K j).comp (e.toRingHom.comp (integralQuotientMap q))
  let i : AdjoinRoot q →+* B := RingHom.pi fun j => {
    toFun := fun x => ⟨ev j x, map_isIntegral_int (ev j)
      ((AdjoinRoot.isIntegral_of_monic hq).isIntegral x)⟩
    map_one' := Subtype.ext (map_one (ev j))
    map_zero' := Subtype.ext (map_zero (ev j))
    map_add' := fun x y => Subtype.ext (map_add (ev j) x y)
    map_mul' := fun x y => Subtype.ext (map_mul (ev j) x y) }
  have hi₀ (a : AdjoinRoot q) : jB (i a) = e (integralQuotientMap q a) := rfl
  have hi : Function.Injective i := by
    intro a b h
    apply integralQuotientMap_injective q hq
    apply e.injective
    rw [← hi₀, ← hi₀, h]
  have hmultiple (x : B) : ∃ n : ℤ, n ≠ 0 ∧ ∃ a : AdjoinRoot q, i a = (n : B) * x := by
    obtain ⟨n, hn, a, ha⟩ := integralQuotientMap_clear_denominator q (e.symm (jB x))
    refine ⟨n, hn, a, hjB ?_⟩
    rw [hi₀, ha, map_mul, e.apply_symm_apply, map_intCast, map_mul, map_intCast]
  let b := Pi.basis (fun j : η => NumberField.RingOfIntegers.basis (K j))
  obtain ⟨z, hz, hzi⟩ := uniform_order_denominator b i hmultiple
  have hint (x : B) : IsIntegral ℤ x :=
    integral_pi_of_finite x (fun j => NumberField.RingOfIntegers.isIntegral (x j))
  have hcancel {x y : B} (h : (p : B) * x = (p : B) * y) : x = y := by
    funext j
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (congrFun h j)
  obtain ⟨w, hw, hwi⟩ := exists_primeTo_annihilator i hi p hp
    (integralQuotientMod_reduced q p hp hsq) hint hcancel z hz hzi
  let E := (intRootResidueEquiv p q).trans ((residueHomEquivOfIndex i hi p hp w hw hwi).symm.trans
    ((piResidueHomEquiv (fun j : η => 𝓞 (K j)) (ZMod p)).symm.trans
     (Equiv.sigmaCongrRight (fun j => (normPrimeIdealResidueEquiv (K := K j) p hp).symm))))
  let C (j : η) := {I : Ideal (𝓞 (K j)) // I.absNorm = p}
  letI (j : η) : Finite (C j) := Finite.of_injective (fun a => E.symm ⟨j, a⟩) (by
    intro a b h
    exact eq_of_heq (Sigma.mk.inj_iff.mp (E.symm.injective h)).2)
  rw [goodPrime_normalization_rootCard f hn p hp hbad, Nat.card_congr E,
    Nat.card_sigma, finsum_eq_sum_of_fintype]
  rfl

end Hilbert326.Revised
