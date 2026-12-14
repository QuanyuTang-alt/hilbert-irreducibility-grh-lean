module

public import Hilbert326.FiberAlgebra
public import Hilbert326.FactorCount
public import Hilbert326.IntegralSpecialization

/-! The components of the specialization algebra are indexed by exactly its
normalized rational irreducible factors. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial Ideal UniqueFactorizationMonoid

/-- Maximal ideals of a polynomial quotient correspond precisely to normalized factors. -/
theorem normalizedFactors_card_maximalSpectrum (g : ℚ[X]) (hg : g ≠ 0) :
    (normalizedFactors g).toFinset.card = Nat.card (MaximalSpectrum (AdjoinRoot g)) := by
  classical
  let q := AdjoinRoot.mk g
  have hq : Function.Surjective q := AdjoinRoot.mk_surjective
  have hk : RingHom.ker q = Ideal.span {g} := Ideal.mk_ker
  let S := (normalizedFactors g).toFinset
  have hmem (f : ℚ[X]) : f ∈ S ↔ Irreducible f ∧ f.Monic ∧ f ∣ g :=
    Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hg)
  have hle (f : S) : RingHom.ker q ≤ Ideal.span {f.val} := by
    rw [hk, Ideal.span_singleton_le_span_singleton]
    exact ((hmem f.val).mp f.property).2.2
  let m (f : S) : MaximalSpectrum (AdjoinRoot g) := by
    letI : (Ideal.span {f.val}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible ((hmem f.val).mp f.property).1
    exact ⟨(Ideal.span {f.val}).map q, Ideal.IsMaximal.map_of_surjective_of_ker_le hq (hle f)⟩
  have hcomap (f : S) : (m f).asIdeal.comap q = Ideal.span {f.val} := by
    change ((Ideal.span {f.val}).map q).comap q = _
    rw [Ideal.comap_map_of_surjective _ hq, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr (hle f)]
  have hm : Function.Bijective m := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply eq_of_monic_of_associated ((hmem a.val).mp a.property).2.1
        ((hmem b.val).mp b.property).2.1
      apply Ideal.span_singleton_eq_span_singleton.mp
      rw [← hcomap a, ← hcomap b, hab]
    · intro I
      let J := I.asIdeal.comap q
      letI : I.asIdeal.IsMaximal := I.isMaximal
      have hJ : J.IsMaximal := Ideal.comap_isMaximal_of_surjective q hq
      let a := Submodule.IsPrincipal.generator J
      have ha : Ideal.span {a} = J := Ideal.span_singleton_generator J
      have haI : Irreducible a :=
        (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField (Polynomial.not_isField ℚ)).mpr
          (by change (Ideal.span {a}).IsMaximal; exact ha.symm ▸ hJ)
      have hker : RingHom.ker q ≤ J := by
        rw [RingHom.ker_eq_comap_bot]
        exact Ideal.comap_mono bot_le
      have had : a ∣ g := by
        apply Ideal.span_singleton_le_span_singleton.mp
        simpa only [hk, ha] using hker
      let f : S := ⟨normalize a, (hmem _).mpr ⟨(normalize_associated a).symm.irreducible haI,
        monic_normalize haI.ne_zero, (normalize_associated a).dvd.trans had⟩⟩
      refine ⟨f, MaximalSpectrum.ext ?_⟩
      apply Ideal.comap_injective_of_surjective q hq
      rw [hcomap f]
      exact (Ideal.span_singleton_eq_span_singleton.mpr (normalize_associated a)).trans ha
  change S.card = Nat.card (MaximalSpectrum (AdjoinRoot g))
  rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective m hm)

/-- On all good fibers the indexing type used by the field sum has the same
cardinality as the actual distinct factor count. -/
theorem specializationFactors_card_fiberAlgebra (P : Hilbert326.Bivariate)
    (hi : Irreducible (Hilbert326.genericFiber P)) (hy : 0 < Hilbert326.yDegree P)
    (t : ℤ) (ht : t ∉ discardSet P) :
    (specializationFactors P t).card =
      Nat.card (MaximalSpectrum (fiberAlgebra (specializeInt (primitiveFiber P) t))) := by
  let f := specializeInt (primitiveFiber P) t
  have hs : (f.map (Int.castRingHom ℚ)).Separable := by
    rw [specializeInt_map_rat]
    exact (specialize_off_discardSet P hi t ht).2.2
  have h := normalizedFactors_card_maximalSpectrum (f.map (Int.castRingHom ℚ)) hs.ne_zero
  change (normalizedFactors (Hilbert326.specialize (primitiveFiber P) t)).toFinset.card =
    Nat.card (MaximalSpectrum (AdjoinRoot (f.map (Int.castRingHom ℚ))))
  rw [← specializeInt_map_rat]
  exact h

end Hilbert326.Revised
