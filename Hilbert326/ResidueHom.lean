module

public import Hilbert326.PrimeIdeals
public import Mathlib.RingTheory.AdjoinRoot

/-! Residue maps to the prime field, used to compare roots with norm-p ideals. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial
open scoped NumberField

/-- Any ideal of norm `p` has a unique residue map to `ZMod p` with that kernel. -/
def normPrimeIdealResidueEquiv {K : Type} [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) :
    {I : Ideal (𝓞 K) // I.absNorm = p} ≃ (𝓞 K →+* ZMod p) := by
  classical
  let residueEquiv (I : {I : Ideal (𝓞 K) // I.absNorm = p}) : (𝓞 K ⧸ I.val) ≃+* ZMod p := by
    have hcard : Nat.card (𝓞 K ⧸ I.val) = p := (Ideal.absNorm_eq_natCard I.val).symm.trans I.prop
    have hpos : 0 < Nat.card (𝓞 K ⧸ I.val) := hcard.symm ▸ hp.pos
    letI : Finite (𝓞 K ⧸ I.val) := (Nat.card_pos_iff.mp hpos).2
    letI : Fintype (𝓞 K ⧸ I.val) := Fintype.ofFinite _
    exact (ZMod.ringEquivOfPrime (𝓞 K ⧸ I.val) hp
      ((Nat.card_eq_fintype_card.symm).trans hcard)).symm
  let toHom (I : {I : Ideal (𝓞 K) // I.absNorm = p}) : 𝓞 K →+* ZMod p :=
    (residueEquiv I).toRingHom.comp (Ideal.Quotient.mk I.val)
  have hker (I : {I : Ideal (𝓞 K) // I.absNorm = p}) : RingHom.ker (toHom I) = I.val := by
    ext x
    rw [RingHom.mem_ker]
    let e := residueEquiv I
    change e (Ideal.Quotient.mk I.val x) = 0 ↔ x ∈ I.val
    constructor
    · intro hx
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact e.injective (hx.trans e.map_zero.symm)
    · intro hx
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  refine Equiv.ofBijective toHom ⟨?_, ?_⟩
  · intro I J hIJ
    exact Subtype.ext ((hker I).symm.trans ((congrArg RingHom.ker hIJ).trans (hker J)))
  · intro g
    have hg := ZMod.ringHom_surjective g
    let e := g.quotientKerEquivOfSurjective hg
    let I : {I : Ideal (𝓞 K) // I.absNorm = p} := ⟨RingHom.ker g, by
      rw [Ideal.absNorm_eq_natCard, Nat.card_congr e.toEquiv, Nat.card_zmod]⟩
    have hl : ∀ x : 𝓞 K, x ∈ I.val → toHom I x = 0 := by
      intro x hx
      rw [← hker I] at hx
      exact RingHom.mem_ker.mp hx
    let q := I.val
    let h := Ideal.Quotient.lift q (toHom I) hl
    have he : h.comp e.symm.toRingHom = RingHom.id (ZMod p) := Subsingleton.elim _ _
    refine ⟨I, RingHom.ext fun x => ?_⟩
    have hx := RingHom.congr_fun he (g x)
    change h (e.symm (g x)) = g x at hx
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply hg, Ideal.Quotient.lift_mk] at hx
    exact hx

/-- For a polynomial over the prime field, its distinct roots are precisely
its quotient algebra's ring maps to that prime field. -/
def zmodRootResidueEquiv (p : ℕ) (f : (ZMod p)[X]) :
    {r : ZMod p // f.eval r = 0} ≃ (AdjoinRoot f →+* ZMod p) := by
  let toHom (r : {r : ZMod p // f.eval r = 0}) :=
    AdjoinRoot.lift (RingHom.id (ZMod p)) r.val r.prop
  have hroot (r : {r : ZMod p // f.eval r = 0}) : toHom r (AdjoinRoot.root f) = r.val :=
    AdjoinRoot.lift_root _
  refine Equiv.ofBijective toHom ⟨?_, ?_⟩
  · intro s t h
    exact Subtype.ext ((hroot s).symm.trans ((congrArg (fun g => g (AdjoinRoot.root f)) h).trans (hroot t)))
  · intro g
    have hc : g.comp (AdjoinRoot.of f) = RingHom.id (ZMod p) := Subsingleton.elim _ _
    have he (P : (ZMod p)[X]) : g (AdjoinRoot.mk f P) = P.eval (g (AdjoinRoot.root f)) := by
      rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq, hom_eval₂, hc]
      rfl
    have hr : f.eval (g (AdjoinRoot.root f)) = 0 := by
      rw [← he, AdjoinRoot.mk_self, map_zero]
    refine ⟨⟨_, hr⟩, RingHom.ext fun x => ?_⟩
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [he]
    exact AdjoinRoot.lift_mk _ _

/-- The analogous correspondence for an integral polynomial uses its actual
integer quotient, and works without monicity or squarefreeness. -/
def intRootResidueEquiv (p : ℕ) (f : ℤ[X]) :
    {r : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) r = 0} ≃
      (AdjoinRoot f →+* ZMod p) := by
  let toHom (r : {r : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) r = 0}) :=
    AdjoinRoot.lift (Int.castRingHom (ZMod p)) r.val r.prop
  have hroot (r : {r : ZMod p // f.eval₂ (Int.castRingHom (ZMod p)) r = 0}) :
      toHom r (AdjoinRoot.root f) = r.val := AdjoinRoot.lift_root _
  refine Equiv.ofBijective toHom ⟨?_, ?_⟩
  · intro s t h
    exact Subtype.ext ((hroot s).symm.trans ((congrArg (fun g => g (AdjoinRoot.root f)) h).trans (hroot t)))
  · intro g
    have hc : g.comp (AdjoinRoot.of f) = Int.castRingHom (ZMod p) := Subsingleton.elim _ _
    have he (P : ℤ[X]) : g (AdjoinRoot.mk f P) =
        P.eval₂ (Int.castRingHom (ZMod p)) (g (AdjoinRoot.root f)) := by
      rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq, hom_eval₂, hc]
    have hr : f.eval₂ (Int.castRingHom (ZMod p)) (g (AdjoinRoot.root f)) = 0 := by
      rw [← he, AdjoinRoot.mk_self, map_zero]
    refine ⟨⟨_, hr⟩, RingHom.ext fun x => ?_⟩
    obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [he]
    exact AdjoinRoot.lift_mk _ _

/-- A ring homomorphism from a finite product to a field selects exactly one
factor. This is also valid for an empty product (both sides are empty). -/
def piResidueHomEquiv {ι : Type*} [Fintype ι] (R : ι → Type*) [∀ i, CommRing (R i)]
    (k : Type*) [Field k] : (Σ i, R i →+* k) ≃ ((∀ i, R i) →+* k) := by
  classical
  let φ (u : Σ i, R i →+* k) := u.2.comp (Pi.evalRingHom R u.1)
  refine Equiv.ofBijective φ ⟨?_, ?_⟩
  · rintro ⟨i, f⟩ ⟨j, g⟩ h
    have hij : i = j := by
      by_contra hne
      have he := RingHom.congr_fun h (Pi.single i (1 : R i))
      change f (Pi.single i (1 : R i) i) = g (Pi.single i (1 : R i) j) at he
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), map_one, map_zero] at he
      exact one_ne_zero he
    subst j
    congr 1
    apply RingHom.ext
    intro x
    have he := RingHom.congr_fun h (Pi.single i x)
    change f (Pi.single i x i) = g (Pi.single i x i) at he
    simpa only [Pi.single_eq_same] using he
  · intro F
    let e (i : ι) : ∀ j, R j := Pi.single i 1
    have hsum : (∑ i, F (e i)) = 1 := by
      rw [← map_sum]
      have he : (∑ i, e i) = 1 := by
        simpa only [e, Pi.one_apply] using (Finset.univ_sum_single (1 : ∀ j, R j))
      rw [he, map_one]
    have hw : ∃ i, F (e i) ≠ 0 := by
      by_contra! h
      simp [h] at hsum
    obtain ⟨i, hi⟩ := hw
    have hmul : e i * e i = e i := by simp [e, ← Pi.single_mul]
    have h1 : F (e i) = 1 := by
      have he := congrArg F hmul
      rw [map_mul, ← mul_one (F (e i))] at he
      exact mul_left_cancel₀ hi (by simpa only [mul_one] using he)
    let g : R i →+* k := {
      toFun := fun x => F (Pi.single i x)
      map_zero' := by simp
      map_one' := h1
      map_add' := fun x y => by rw [Pi.single_add, map_add]
      map_mul' := fun x y => by rw [Pi.single_mul, map_mul] }
    refine ⟨⟨i, g⟩, RingHom.ext fun x => ?_⟩
    change F (Pi.single i (x i)) = F x
    rw [← one_mul (x i), Pi.single_mul_left, map_mul, h1, one_mul]

end Hilbert326.Revised
