module

public import Hilbert326.PlaneCurveBridge
public import Hilbert326.GoodPrimePointBound
public import StacksFrontier.AlgebraicGeometry.Curves.WeilBound.WeilBound
public import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveSituation
public import StacksFrontier.AlgebraicGeometry.Curves.PlaneCurveGenusExplicit
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GeometricGenusLeGenusUnconditional
public import StacksFrontier.AlgebraicGeometry.Curves.Models.PlaneCurveModelBaseChange
public import StacksFrontier.AlgebraicGeometry.Curves.ModelGlobalSections
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleBaseChange
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.RingTheory.Smooth.PlaneHypersurface
public import StacksFrontier.RingTheory.Smooth.RegularLocalRing.SeparableResidueRegular
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.EmbeddedCharacterization
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Reduced

@[expose] public noncomputable section


namespace Hilbert326.Revised

open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Models.PlaneCurveModel

universe u

/-- The projective closure constructed from a full-degree homogenization. -/
def projectiveClosureOfEquation {k : Type u} [Field k] (f : MvPolynomial (Fin 2) k)
    (hf : Irreducible f) : ProjectivePlaneCurve k :=
  ProjectivePlaneCurve.ofEquation (planeHomogenize f) (planeHomogenize_isHomogeneous f)
    (planeHomogenize_irreducible f hf) (planeHomogenize_ne_C_mul_X_zero f hf.ne_zero)

theorem projectiveClosureOfEquation_affine_equation {k : Type u} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f) :
    (projectiveClosureOfEquation f hf).affineChart.equation = f := by
  change MvPolynomial.aeval ![1, X (0 : Fin 2), X (1 : Fin 2)] (planeHomogenize f) = f
  rw [← planeDehomogenize_eq_aeval_vector, planeDehomogenize_planeHomogenize]

theorem projectiveClosureOfEquation_geometricallyIrreducible {k Ω : Type u}
    [Field k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f)
    (hₐ : Irreducible (MvPolynomial.map (algebraMap k Ω) f)) :
    GeometricallyIrreducible (projectiveClosureOfEquation f hf).toSpec := by
  let H := planeHomogenize f
  let hH := planeHomogenize_isHomogeneous f
  let D := projectiveClosureOfEquation f hf
  let φ := algebraMap k Ω
  let HΩ := MvPolynomial.map φ H
  have hΩ : Irreducible HΩ := map_planeHomogenize_irreducible φ f hₐ
  have hΩX (a : Ω) : HΩ ≠ C a * X (0 : Fin 3) := by
    change MvPolynomial.map φ (planeHomogenize f) ≠ _
    rw [map_planeHomogenize]
    exact planeHomogenize_ne_C_mul_X_zero _ hₐ.ne_zero a
  letI := ProjectivePlaneCurve.isIntegral_scheme HΩ (hH.map φ) hΩ hΩX
  have hp := isPullback_mapMap_algebraMap H hH Ω
  letI : IrreducibleSpace (pullback D.toSpec (Spec.map (CommRingCat.ofHom φ)) : Scheme.{u}) :=
    hp.isoPullback.hom.homeomorph.irreducibleSpace_iff.mp inferInstance
  apply (geometricallyIrreducible_iff_baseChange_fieldExtension k Ω D.toSpec).mpr
  exact geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed Ω _
    (pullback.snd D.toSpec (Spec.map (CommRingCat.ofHom φ)))

theorem projectiveClosureOfEquation_genus {k : Type u} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f) :
    genus (projectiveClosureOfEquation f hf).toSpec =
      (f.totalDegree - 1) * (f.totalDegree - 2) / 2 := by
  let D := projectiveClosureOfEquation f hf
  let i := Stacks.Models.PlaneCurveModel.embedding D.equation D.isHomogeneous_equation
  have hno : HasNoEmbeddedPoints D.curve := by
    intro x hx
    obtain ⟨hass, hng⟩ := (isEmbeddedPoint_iff_not_genericPoint D.curve x).mp hx
    have hweak : x ∈ Stacks.Divisors.schemeWeaklyAssociatedPoints D.curve :=
      associatedPoints_subset_weaklyAssociatedPoints _ hass
    rw [weaklyAssociatedPointsOfScheme_eq_genericPoints] at hweak
    exact hng ⟨closure {x}, hweak, isGenericPoint_closure⟩
  have hdim : topologicalKrullDim D.curve = 1 :=
    IsCurve.topologicalKrullDim_eq_one (k := k) (f := D.toSpec)
  have hequi : ∀ W ∈ irreducibleComponents D.curve, topologicalKrullDim W = 1 := by
    intro W hW
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hW
    subst W
    rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ D.curve).isHomeomorph, hdim]
  have hI := idealOfClosedSubscheme_embedding D.equation D.isHomogeneous_equation
    0 D.not_X_zero_dvd_equation
  have HE := ProjectiveSpectrum.Proj.genus_eq_of_explicit i hno hdim hequi D.equation hI
  change genus D.toSpec = _
  have hdegree : D.equation.totalDegree = f.totalDegree :=
    planeHomogenize_totalDegree f hf.ne_zero
  exact HE.trans (by rw [hdegree])

theorem projectiveClosureOfEquation_normalization_genus_le {k : Type u} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f) :
    genus (projectiveClosureOfEquation f hf).abstractCurveToSpec ≤
      (f.totalDegree - 1) * (f.totalDegree - 2) / 2 := by
  let D := projectiveClosureOfEquation f hf
  change genus D.abstractCurveToSpec ≤ _
  rw [← D.abstractCurveMap_comp_toSpec, ← projectiveClosureOfEquation_genus f hf]
  exact genus_normalizationOverField_le k D.toSpec
    (IsCurve.topologicalKrullDim_eq_one (k := k) (f := D.toSpec)).le

theorem planeAffineIdeal_eq {k : Type u} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f) :
    Ideal.span {f} = (projectiveClosureOfEquation f hf).affineChart.ideal := by
  rw [AffinePlaneCurve.ideal, projectiveClosureOfEquation_affine_equation]

def affineCoordinateRingIsoChart {k : Type u} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f) :
    planeCoordinateRing f ≃+* Γ((projectiveClosureOfEquation f hf).curve,
      (projectiveClosureOfEquation f hf).chart) :=
  (Ideal.quotEquivOfEq (planeAffineIdeal_eq f hf)).trans
    (projectiveClosureOfEquation f hf).coordinateRingEquiv

private theorem affineCoordinateRingIsoChart_algebraMap {k : Type u} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f) (a : k) :
    affineCoordinateRingIsoChart f hf (algebraMap k (planeCoordinateRing f) a) =
      ((projectiveClosureOfEquation f hf).toSpec.appLE ⊤
        (projectiveClosureOfEquation f hf).chart le_top).hom ((Scheme.ΓSpecIso (.of k)).inv.hom a) := by
  let D := projectiveClosureOfEquation f hf
  change D.coordinateRingEquiv ((Ideal.quotEquivOfEq (planeAffineIdeal_eq f hf))
    (Ideal.Quotient.mk (Ideal.span {f}) (C a))) = _
  rw [Ideal.quotEquivOfEq_mk]
  exact D.coordinateRingEquiv_algebraMap a

/-- The standard affine chart as an open immersion from its coordinate equation. -/
def planeAffineChartMap {k : Type u} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f) :
    Spec (.of (planeCoordinateRing f)) ⟶ (projectiveClosureOfEquation f hf).curve :=
  affineChartMapOfRingEquiv (projectiveClosureOfEquation f hf).isAffineOpen_chart
    (affineCoordinateRingIsoChart f hf)

instance planeAffineChartMap_isOpenImmersion {k : Type u} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : Irreducible f) :
    IsOpenImmersion (planeAffineChartMap f hf) := by
  unfold planeAffineChartMap
  infer_instance

theorem planeAffineChartMap_toSpec {k : Type u} [Field k] (f : MvPolynomial (Fin 2) k)
    (hf : Irreducible f) :
    planeAffineChartMap f hf ≫ (projectiveClosureOfEquation f hf).toSpec = planeAffineToSpec f :=
  affineChartMapOfRingEquiv_toSpec (projectiveClosureOfEquation f hf).toSpec
    (projectiveClosureOfEquation f hf).isAffineOpen_chart (affineCoordinateRingIsoChart f hf)
    (algebraMap k (planeCoordinateRing f)) (affineCoordinateRingIsoChart_algebraMap f hf)

end Hilbert326.Revised


namespace Hilbert326.Revised

open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology

universe u

private theorem regularAt_primeField_plane_point (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) (hf : Irreducible f)
    (z : nonsingularPrimeAffineZeros p f) :
    let a := (planeAffineZerosEquivSpecHom f (K := ZMod p) z.val).val
    IsRegularLocalRing ((Spec (.of (planeCoordinateRing f))).presheaf.stalk
      (a (IsLocalRing.closedPoint (ZMod p)))) := by
  let k := ZMod p
  let ψ := planeAffineZeroAlgHom f z.val
  let A := planeCoordinateRing f
  let a := Spec.map (CommRingCat.ofHom ψ.toRingHom)
  let q : PrimeSpectrum A := a (IsLocalRing.closedPoint k)
  change IsRegularLocalRing ((Spec (.of A)).presheaf.stalk q)
  obtain ⟨i, hi⟩ := z.property
  have hm : pderiv i f ∉ q.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {f})) := by
    intro h
    change ψ (Ideal.Quotient.mk (Ideal.span {f}) (pderiv i f)) ∈ IsLocalRing.maximalIdeal k at h
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot, planeAffineZeroAlgHom_apply_mk] at h
    exact hi h
  have hsm : Algebra.IsSmoothAt k q.asIdeal :=
    (Stacks.Curves.isSmoothAt_iff_exists_pderiv_notMem hf.ne_zero hf.not_isUnit q.asIdeal).mpr ⟨i, hm⟩
  letI : Algebra.IsTranscendentalSeparable k q.asIdeal.ResidueField :=
    Algebra.isTranscendentalSeparable_of_perfectField _ _
  letI : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
    (Algebra.isSmoothAt_iff_isRegularLocalRing q.asIdeal (Localization.AtPrime q.asIdeal)).mp hsm
  exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (.of A) q).commRingCatIsoToRingEquiv.symm

/-- The nonsingular affine points of an irreducible plane curve embed into
the prime-field points of the normalization of its projective closure. -/
def nonsingularPrimeAffineZerosEmbeddingNormalization (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) (hf : Irreducible f) :
    nonsingularPrimeAffineZeros p f ↪
      fieldValuedPoints (projectiveClosureOfEquation f hf).abstractCurveToSpec (ZMod p) := by
  let k := ZMod p
  let D := projectiveClosureOfEquation f hf
  let j := planeAffineChartMap f hf
  let b := Spec.map (CommRingCat.ofHom (algebraMap k k))
  let H : nonsingularPrimeAffineZeros p f ↪
      {a : Spec (.of k) ⟶ D.curve // a ≫ D.toSpec = b ∧
        Set.range a ⊆ Set.range D.regularOpen.ι} :=
    { toFun := fun z =>
        let a := planeAffineZerosEquivSpecHom f (K := k) z.val
        ⟨a.val ≫ j, by
          constructor
          · rw [Category.assoc, planeAffineChartMap_toSpec]
            exact a.property
          · rw [Scheme.Opens.range_ι]
            rintro y ⟨x, rfl⟩
            let x₀ : Spec (.of k) := IsLocalRing.closedPoint k
            have hx : x = x₀ := Subsingleton.elim _ _
            subst x
            change IsRegularLocalRing (D.curve.presheaf.stalk (j (a.val x₀)))
            letI := regularAt_primeField_plane_point p f hf z
            letI : IsIso (j.stalkMap (a.val (IsLocalRing.closedPoint k))) :=
              (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
            exact IsRegularLocalRing.of_ringEquiv
              (asIso (j.stalkMap (a.val (IsLocalRing.closedPoint k)))).commRingCatIsoToRingEquiv.symm⟩
      inj' := by
        intro z w h
        apply Subtype.ext
        apply (planeAffineZerosEquivSpecHom f (K := k)).injective
        apply Subtype.ext
        exact (cancel_mono j).mp (congrArg Subtype.val h) }
  letI := D.isIso_abstractCurveMap_restrict_regularOpen
  exact H.trans (liftRelativePointsOnOpen D.abstractCurveMap D.regularOpen D.toSpec b)

private theorem finiteRelativeFieldPoints {k : Type u} [Field k] [Finite k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [QuasiCompact f] :
    Finite (fieldValuedPoints f k) := by
  let S := {x : closedPoints X // residueDegree f x.val = 1}
  letI : Finite S :=
    ((finite_setOf_closedPoints_residueDegree_le f 1).subset
      (t := {x : closedPoints X | residueDegree f x.val = 1}) fun _ hx => le_of_eq hx).to_subtype
  have hdeg {x : X} (σ : residueEmbeddings f k x) :
      IsClosed ({x} : Set X) ∧ residueDegree f x = 1 := by
    obtain ⟨hc, hd⟩ := isClosed_and_dvd_of_residueEmbeddings f k x σ
    rw [Module.finrank_self] at hd
    exact ⟨hc, Nat.dvd_one.mp hd⟩
  let e : (Σ x : X, residueEmbeddings f k x) ↪ S :=
    { toFun := fun c => ⟨⟨c.1, (hdeg c.2).1⟩, (hdeg c.2).2⟩
      inj' := by
        rintro ⟨x, σ⟩ ⟨y, τ⟩ h
        have hxy : x = y := congrArg (fun s : S => s.val.val) h
        subst y
        have hcard : Nat.card (residueEmbeddings f k x) = 1 := by
          rw [natCard_residueEmbeddings, Module.finrank_self, (hdeg σ).2]
          simp
        letI := (Nat.card_eq_one_iff_unique.mp hcard).1
        exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)) }
  exact Finite.of_injective (e ∘ fieldValuedPointsEquiv f k)
    (e.injective.comp (fieldValuedPointsEquiv f k).injective)

/-- Weil's estimate on the normalized projective closure, together with
the injection from nonsingular affine points and the geometric genus bound. -/
theorem primeFieldPlaneNonsingularModel (p : ℕ) [Fact p.Prime] {K : Type}
    [Field K] [IsAlgClosed K] [Algebra (ZMod p) K]
    (f : MvPolynomial (Fin 2) (ZMod p)) (hf : Irreducible f)
    (hₐ : Irreducible (MvPolynomial.map (algebraMap (ZMod p) K) f)) :
    ∃ (A : Type) (_ : Finite A) (_ : nonsingularPrimeAffineZeros p f ↪ A) (g : ℕ),
      g ≤ (f.totalDegree - 1) * (f.totalDegree - 2) / 2 ∧
        (Nat.card A : ℝ) ≤ p + 1 + 2 * g * Real.sqrt p := by
  let k := ZMod p
  let D := projectiveClosureOfEquation f hf
  letI : GeometricallyIrreducible D.toSpec :=
    projectiveClosureOfEquation_geometricallyIrreducible f hf hₐ
  letI : GeometricallyIrreducible D.abstractCurveToSpec :=
    D.model.geometricallyIrreducible_structureMap k
  letI : Smooth D.abstractCurveToSpec :=
    smooth_of_isRegular_over_perfectField (k := k) D.abstractCurveToSpec D.isRegular_abstractCurve
  let A := fieldValuedPoints D.abstractCurveToSpec k
  let g := genus D.abstractCurveToSpec
  let j := nonsingularPrimeAffineZerosEmbeddingNormalization p f hf
  have hw := WeilBound.abs_natCard_fieldValuedPoints_sub_le D.abstractCurveToSpec k
  have hWE : (Nat.card A : ℝ) ≤ p + 1 + 2 * g * Real.sqrt p := by
    have h := (abs_le.mp hw).2
    change (Nat.card A : ℝ) - (Fintype.card (ZMod p) : ℝ) - 1 ≤
      2 * (g : ℝ) * Real.sqrt (Fintype.card (ZMod p) : ℝ) at h
    rw [ZMod.card] at h
    linarith only [h]
  exact ⟨A, finiteRelativeFieldPoints D.abstractCurveToSpec, j, g,
    projectiveClosureOfEquation_normalization_genus_le f hf, hWE⟩

end Hilbert326.Revised


namespace Hilbert326.Revised

open MvPolynomial

/-- The fixed-component form of the affine plane-curve Weil bound, suitable
for the Frobenius-fixed components of a completely reduced plane equation. -/
theorem primeFieldPlanePointBound_of_fixed (p : ℕ) (hp : p.Prime)
    {K : Type} [Field K] [IsAlgClosed K] [CharP K p] :
    letI : Fact p.Prime := ⟨hp⟩
    letI : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
    ∀ g : MvPolynomial (Fin 2) K, Irreducible g →
      MvPolynomial.map (frobenius K p) g = g → g.totalDegree < p →
      ((componentRationalPoints p g).card : ℝ) ≤
        p + 2 * Real.sqrt p * (g.totalDegree : ℝ)^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
  intro g hg hfix hdeg
  apply componentRationalPoints_le_of_descended_weil_bound p hp g hg hfix hdeg
  intro f hir hfd
  have hIrred := irreducible_of_irreducible_coefficient_map (algebraMap (ZMod p) K) f hir
  obtain ⟨A, hA, j, genus, hgenus, hWeil⟩ := primeFieldPlaneNonsingularModel p f hIrred hir
  letI := hA
  exact componentRationalPoints_le_of_weil_bound p f hir hfd j genus hgenus hWeil


/-- The proved geometric input for the final specialization proof. -/
theorem affinePlaneWeilUpper_proved : AffinePlaneWeilUpper := by
  intro p hp
  letI : Fact p.Prime := ⟨hp⟩
  let k := AlgebraicClosure (ZMod p)
  letI : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  letI : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  letI : ExpChar k p := .prime hp
  exact primeFieldPlanePointBound_of_fixed p hp (K := k)

end Hilbert326.Revised
