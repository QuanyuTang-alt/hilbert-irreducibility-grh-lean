module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Sites.Equivalence
public import StacksCore.CategoryTheory.Abelian.DeltaFunctor.Effaceable
public import StacksFrontier.Homology.DerivedIndexing.Basic
public import StacksFrontier.CategoryTheory.Sites.AbelianSheafificationExistence
public import StacksFrontier.CategoryTheory.Sites.GlobalSections
public import StacksFrontier.CategoryTheory.Sites.SmallSiteSheafification
public import StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelian
public import StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelianSmall
import StacksCore.Tactic.StacksAttribute

/-!
# Cohomology of modules on a ringed site, and higher direct images

Let `(C, J)` be a site and `O` a sheaf of rings on it. `GlobalSectionRing O` is the ring
`Γ(C, O)` of compatible families of sections of `O`, and `globalSectionsFunctor O` sends a
sheaf of `O`-modules to its `Γ(C, O)`-module of compatible global sections. The named
equivalences `globalSectionsEquivTerminalHom` and `globalSectionRingEquivTerminalHom`
identify these with the source's definition of global sections as maps out of the terminal
presheaf, which is what makes the construction correct on a site with no final object.

`globalModuleCohomology O n` is the `n`-th right derived functor of this module-valued
functor, and `globalModuleCohomologyIso` identifies it canonically with the cohomology of the
global sections of any injective resolution — the displayed equation of the source — while
`globalModuleCohomologyIso_hom_naturality` records that the identification is compatible with
maps of modules and of resolutions. `cohomologyFunctor` is the same construction written out
on a small site, and `exists_universal_cohomologyDeltaFunctor` is the assertion that these
functors, together with their action on morphisms, form a universal cohomological
`δ`-functor: the higher right derived functors vanish on injective objects, so Stacks 010T
applies.

For higher direct images along a morphism of ringed topoi there is nothing new to construct:
they are the right derived functors of the module pushforward
`Stacks.Sheaves.RingedToposModules.pushforwardModules`, and Mathlib's
`CategoryTheory.InjectiveResolution.isoRightDerivedObj` already computes the right derived
functors of an arbitrary additive functor from an arbitrary injective resolution. Tag 071I is
therefore registered against those declarations rather than restated.

## Main definitions

* `Stacks.Cohomology.SiteModules.globalSectionsFunctor`: global sections of a sheaf of
  `O`-modules, as a module over `Γ(C, O)`.
* `Stacks.Cohomology.SiteModules.globalModuleCohomology`: its right derived functors, the
  cohomology of `O`-modules on the whole site.
* `Stacks.Cohomology.SiteModules.cohomologyFunctor`: the same on a small site, with the module
  universe equal to the site's.

## Main results

* `Stacks.Cohomology.SiteModules.globalModuleCohomologyIso` and
  `globalModuleCohomologyIso_hom_naturality`: cohomology is the cohomology of the global
  sections of an injective resolution, naturally.
* `Stacks.Cohomology.SiteModules.exists_universal_cohomologyDeltaFunctor`: the cohomology
  functors form a universal cohomological `δ`-functor.
* `Stacks.Cohomology.SiteModules.moduleSheavesEnoughInjectives`: sheaves of `O`-modules on an
  arbitrary site have enough injectives once the module universe contains the site and the
  structure rings. This is what makes the derived functors above exist; it is not an
  assumption imposed on the user.

## Implementation notes

The site's objects, its morphisms, the structure sheaf of rings and the modules all live in
independent universes. For the derived functors the module universe is enlarged to
`max u v r w`: sheafification of abelian presheaves and the free modules on the shrunken
representables are available there, which is what supplies the Grothendieck abelian structure
and hence enough injectives. The instances are Mathlib's `SheafOfModules.instAbelian`, fed by
`Stacks.SheafOfModules.coefficientSheafification` and `coefficientLocallyBijective`, and
`Stacks.SheafOfModules.Small.isGrothendieckAbelian_sheafOfModules`. The first two are theorems,
not instances (Mathlib's plus construction does not reach `max u v r w`), so the declarations
below supply them with `haveI`, in their statements where the statement needs the abelian
structure. `moduleSheavesAbelian`, `moduleSheavesGrothendieck` and
`moduleSheavesEnoughInjectives` name the structures at `max u v r w` and are not instances: from
a goal, instance search cannot determine the `w` of `max u v r w`.

The source states the computation by an injective resolution as an equality of modules; a
formalisation can only give a canonical isomorphism, since the right derived functor is built
from a *chosen* resolution while the statement compares it with an *arbitrary* one. Its
naturality is the content that the equality is used for.

## References

* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
* [Stacks Project, Tag 071I](https://stacks.math.columbia.edu/tag/071I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance] HasDerivedCategory.standard

universe t u v r w w'

namespace Stacks.Cohomology.SiteModules

section GlobalSections

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) (M : SheafOfModules.{w'} R)

/-- The pointwise additive group structure on the compatible global sections of a sheaf of
modules. -/
instance sectionsAddCommGroup : AddCommGroup M.sections :=
  let S : AddSubgroup (∀ X, M.val.obj X) := AddGrpCat.sectionsAddSubgroup
    (M.val.presheaf ⋙ forget₂ AddCommGrpCat AddGrpCat)
  S.toAddCommGroup

/-- Global sections of an `R`-module are a module over the ring of global sections of `R`. -/
instance sectionsModule : Module (RingCat.sectionsSubring R.obj) M.sections where
  smul r s := M.val.sectionsMk (fun X ↦ r.val X • s.eval X) (by
    intro X Y f
    rw [M.val.map_smul, M.val.sections_property s f]
    exact congrArg (fun r ↦ r • s.eval Y) (r.property f))
  one_smul s := Subtype.ext <| funext fun X ↦ one_smul (R.obj.obj X) (s.eval X)
  mul_smul r t s := Subtype.ext <| funext fun X ↦ mul_smul (r.val X) (t.val X) (s.eval X)
  smul_zero r := Subtype.ext <| funext fun X ↦ (show r.val X • (0 : M.val.obj X) =
      0 from smul_zero _)
  smul_add r s t := Subtype.ext <| funext fun X ↦ smul_add (r.val X) (s.eval X) (t.eval X)
  add_smul r t s := Subtype.ext <| funext fun X ↦ add_smul (r.val X) (t.val X) (s.eval X)
  zero_smul s := Subtype.ext <| funext fun X ↦ zero_smul (R.obj.obj X) (s.eval X)

/-- The zero global section evaluates to zero on every object. -/
@[simp]
lemma sections_zero_eval (X : Cᵒᵖ) : (0 : M.sections).eval X = 0 := rfl

/-- Addition of global sections is computed objectwise. -/
@[simp]
lemma sections_add_eval (s t : M.sections) (X : Cᵒᵖ) :
    (s + t).eval X = s.eval X + t.eval X := rfl

/-- Scalar multiplication by a global section of the ring sheaf is computed objectwise. -/
@[simp]
lemma sections_smul_eval (r : RingCat.sectionsSubring R.obj) (s : M.sections) (X : Cᵒᵖ) :
    (r • s).eval X = r.val X • s.eval X := rfl

/-- Global sections of sheaves of modules, valued in modules over the global sections of the
sheaf of rings. -/
def globalSectionsFunctor : SheafOfModules.{w'} R ⥤
    ModuleCat.{max u w'} (RingCat.sectionsSubring R.obj) where
  obj M := ModuleCat.of _ M.sections
  map f := ModuleCat.ofHom
    { toFun := SheafOfModules.sectionsMap f
      map_add' s t := Subtype.ext <| funext fun X ↦ (f.val.app X).hom.map_add _ _
      map_smul' r s := Subtype.ext <| funext fun X ↦ (f.val.app X).hom.map_smul (r.val
          X) (s.eval X) }
  map_id M := by
    ext s X
    rfl
  map_comp f g := by
    ext s X
    rfl

/-- The global sections functor on sheaves of modules is additive. -/
instance globalSectionsFunctor_additive : (globalSectionsFunctor.{u, v, w, w'} R).Additive where
  map_add {X Y} f g := by
    ext s
    rfl

/-- The map on global sections induced by a morphism of sheaves of modules is computed by
applying the morphism objectwise. -/
@[simp]
lemma globalSectionsFunctor_map_eval {M N : SheafOfModules.{w'} R} (f : M ⟶ N)
    (s : M.sections) (X : Cᵒᵖ) :
    ((globalSectionsFunctor R).map f s).eval X = f.val.app X (s.eval X) := rfl

end GlobalSections

/-- **Stacks Project, Tag 071H.** The cohomology of sheaves of modules on a small site, with
scalars in the ring of global sections of the structure sheaf. -/
@[stacks 071H "cohomology of modules on the whole site", ega "0 12.1.2" "more general"]
abbrev cohomologyFunctor {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (i : ℕ) :
    SheafOfModules.{u} R ⥤ ModuleCat.{u} (RingCat.sectionsSubring R.obj) :=
  (globalSectionsFunctor R).rightDerived i

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (O : Sheaf J RingCat.{r})

/-- The ring `Γ(C, O)` of compatible families of sections of the structure sheaf. -/
abbrev GlobalSectionRing := RingCat.sectionsSubring O.obj

/-- Global sections of an `O`-module, as compatible families on the whole site. -/
abbrev GlobalSections (M : SheafOfModules.{w} O) := M.sections

/-- Global sections of a module are maps out of the terminal presheaf of sets, as in the
source. -/
def globalSectionsEquivTerminalHom (M : SheafOfModules.{w} O) :
    GlobalSections O M ≃ Presheaf.globalSections (M.val.presheaf ⋙ forget _) :=
  (Presheaf.globalSectionsEquivSections (M.val.presheaf ⋙ forget _)).symm

/-- The scalars are the global sections of `O` in the source's terminal-presheaf
formulation. -/
def globalSectionRingEquivTerminalHom :
    GlobalSectionRing O ≃ Presheaf.globalSections (O.obj ⋙ forget RingCat) :=
  (Presheaf.globalSectionsEquivSections (O.obj ⋙ forget RingCat)).symm

/-- Forgetting the module structure recovers Mathlib's functor of compatible sections. -/
def globalSectionsFunctorForget :
    globalSectionsFunctor.{u, v, r, w} O ⋙ forget _ ≅ SheafOfModules.sectionsFunctor O :=
  Iso.refl _

/-- Evaluation of a global scalar at an object of the site. -/
def globalSectionEval (X : Cᵒᵖ) : GlobalSectionRing O →+* O.obj.obj X where
  toFun a := a.val X
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The global scalar action is the sectionwise `O`-action. -/
@[simp] theorem globalSections_smul_apply (M : SheafOfModules.{w} O)
    (a : GlobalSectionRing O) (s : GlobalSections O M) (X : Cᵒᵖ) :
    (a • s).eval X = globalSectionEval O X a • s.eval X := rfl

/-! ### Sheaves of modules in a universe containing the site -/

/-- Abelian sheaves admit sheafification in any universe containing the site: this is
`Stacks.SheafOfModules.coefficientSheafification` at `max u v w`, which Mathlib's plus construction
does not reach. -/
theorem site_hasSheafify_addCommGrp : HasSheafify J AddCommGrpCat.{max u v w} :=
  Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v w} J

/-- Sheafification in the ambient universe inverts exactly the locally bijective maps: this is
`Stacks.SheafOfModules.coefficientLocallyBijective` at `max u v w`. -/
theorem site_wEqualsLocallyBijective_addCommGrp :
    J.WEqualsLocallyBijective AddCommGrpCat.{max u v w} :=
  Stacks.SheafOfModules.coefficientLocallyBijective.{u, v, max u v w} J

/-- **Abelian sheaves on any site form a Grothendieck abelian category** in any universe
containing the site.

This is the abelian-sheaf counterpart of `moduleSheavesGrothendieck`, and it is obtained by
transporting the small-site statement along the equivalence with the small model of the
site. -/
@[sga "4 II 6.7" "special case"]
theorem site_isGrothendieckAbelian_addCommGrp :
    haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v w} J
    IsGrothendieckAbelian.{max u v w} (Sheaf J AddCommGrpCat.{max u v w}) :=
  haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v w} J
  haveI := Stacks.SheafOfModules.coefficientSheafification.{max u v w, max u v w, max u v w}
    ((equivSmallModel.{max u v w} C).inverse.inducedTopology J)
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max u v w} J AddCommGrpCat.{max u v w}

/-- **Abelian sheaves on any site have enough injectives** in any universe containing the site:
they form a Grothendieck abelian category. -/
@[ega "0 12.2.1" "partial",
  sga "4 II 6.9" "Remark 6.9, special case",
  sga "4 V 0.2.1" "abelian sheaves on sites"]
theorem site_enoughInjectives_addCommGrp :
    EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w}) :=
  haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v w} J
  have := site_isGrothendieckAbelian_addCommGrp.{u, v, w} (J := J)
  IsGrothendieckAbelian.enoughInjectives

/-- **`Ext`-groups of abelian sheaves on any site exist** in the universe of the morphisms of the
sheaf category, in any universe containing the site. -/
theorem site_hasExt_addCommGrp :
    haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v w} J
    HasExt.{max u v w} (Sheaf J AddCommGrpCat.{max u v w}) :=
  haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v w} J
  have := site_isGrothendieckAbelian_addCommGrp.{u, v, w} (J := J)
  inferInstance

/-- The category of sheaves of modules in an ambient universe is abelian. This is Mathlib's
`SheafOfModules.instAbelian`, whose hypotheses `Stacks.SheafOfModules.coefficientSheafification`
and `Stacks.SheafOfModules.coefficientLocallyBijective` supply; it is not an instance, so that
instance search meets one abelian structure on sheaves of modules. -/
abbrev moduleSheavesAbelian : Abelian (SheafOfModules.{max u v r w} O) :=
  haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v r w} J
  haveI := Stacks.SheafOfModules.coefficientLocallyBijective.{u, v, max u v r w} J
  inferInstance

/-- Sheaves of modules in an ambient universe form a Grothendieck abelian category. The
instance is `Stacks.SheafOfModules.Small.isGrothendieckAbelian_sheafOfModules`, stated at the
module universe of the goal. -/
theorem moduleSheavesGrothendieck :
    haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v r w} J
    haveI := Stacks.SheafOfModules.coefficientLocallyBijective.{u, v, max u v r w} J
    IsGrothendieckAbelian.{max u v r w} (SheafOfModules.{max u v r w} O) :=
  haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v r w} J
  haveI := Stacks.SheafOfModules.coefficientLocallyBijective.{u, v, max u v r w} J
  inferInstance

/-- Sheaves of modules in the ambient universe have enough injectives. This is a consequence
of the generator and sheafification constructions, not an extra hypothesis. -/
@[ega "0 12.2.1" "partial", sga "4 II 6.9" "more general", sga "4 V 0.2.1" "special case"]
theorem moduleSheavesEnoughInjectives :
    EnoughInjectives (SheafOfModules.{max u v r w} O) :=
  haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v r w} J
  haveI := Stacks.SheafOfModules.coefficientLocallyBijective.{u, v, max u v r w} J
  inferInstance

/-- **Stacks Project, Tag 071H.** Cohomology of `O`-modules on the whole site, valued in
`Γ(C, O)`-modules. The independent module universe is enlarged to contain the site and the
structure rings. -/
@[stacks 071H]
def globalModuleCohomology (n : ℕ) :
    SheafOfModules.{max u v r w} O ⥤ ModuleCat.{max u v r w} (GlobalSectionRing O) :=
  haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v r w} J
  haveI := Stacks.SheafOfModules.coefficientLocallyBijective.{u, v, max u v r w} J
  (globalSectionsFunctor.{u, v, r, max u v r w} O).rightDerived n

/-- **Stacks Project, Tag 071H.** The source's equation: global module cohomology is
canonically the cohomology of the sectionwise global sections of any injective resolution,
over the ring `Γ(C, O)`. -/
@[stacks 071H]
def globalModuleCohomologyIso (M : SheafOfModules.{max u v r w} O) :
    haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v r w} J
    haveI := Stacks.SheafOfModules.coefficientLocallyBijective.{u, v, max u v r w} J
    ∀ (I : InjectiveResolution M) (n : ℕ), (globalModuleCohomology.{u, v, r, w} O n).obj M ≅
      (((globalSectionsFunctor O).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex).homology n :=
  haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v r w} J
  haveI := Stacks.SheafOfModules.coefficientLocallyBijective.{u, v, max u v r w} J
  fun I n => I.isoRightDerivedObj (globalSectionsFunctor O) n

/-- The computation is natural in the module and in a compatible map of resolutions. -/
@[reassoc]
theorem globalModuleCohomologyIso_hom_naturality
    {M N : SheafOfModules.{max u v r w} O} (f : M ⟶ N) :
    haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v r w} J
    haveI := Stacks.SheafOfModules.coefficientLocallyBijective.{u, v, max u v r w} J
    ∀ (I : InjectiveResolution M) (K : InjectiveResolution N)
      (φ : I.cocomplex ⟶ K.cocomplex) (_ : I.ι.f 0 ≫ φ.f 0 = f ≫ K.ι.f 0) (n : ℕ),
      (globalModuleCohomology.{u, v, r, w} O n).map f ≫
          (globalModuleCohomologyIso O N K n).hom =
        (globalModuleCohomologyIso O M I n).hom ≫
          ((globalSectionsFunctor O).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
            HomologicalComplex.homologyFunctor _ _ n).map φ :=
  haveI := Stacks.SheafOfModules.coefficientSheafification.{u, v, max u v r w} J
  haveI := Stacks.SheafOfModules.coefficientLocallyBijective.{u, v, max u v r w} J
  fun I K φ comm n =>
    InjectiveResolution.isoRightDerivedObj_hom_naturality f I K φ comm (globalSectionsFunctor O) n

add_to_stacks 071H "The canonical computation from a chosen injective resolution."
  CategoryTheory.InjectiveResolution.isoRightDerivedObj

add_to_stacks 071H "Naturality of the canonical computation, including change of resolution."
  CategoryTheory.InjectiveResolution.isoRightDerivedObj_hom_naturality

/-- **Stacks Project, Tag 071H.** The cohomology functors, with their given action on
morphisms, form a universal cohomological `δ`-functor. -/
@[stacks 071H "the universal cohomological delta-functor"]
theorem exists_universal_cohomologyDeltaFunctor {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u}) :
    ∃ H : DeltaFunctor (SheafOfModules.{u} R)
        (ModuleCat.{u} (RingCat.sectionsSubring R.obj)),
      (∀ i, H.functor i = cohomologyFunctor R i) ∧ H.IsUniversal := by
  refine ⟨Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (globalSectionsFunctor R), fun _ ↦ rfl, ?_⟩
  apply DeltaFunctor.isUniversal_of_isZero_injective
  intro n I hI
  exact Functor.isZero_rightDerived_obj_injective_succ _ n I

/-! ### Higher direct images of modules, Tag 071I -/

add_to_stacks 071I "the higher direct image functors" CategoryTheory.Functor.rightDerived
add_to_sga "1 XI 4.8" "more general" CategoryTheory.Functor.rightDerived
add_to_sga "2 VIII 1.2" CategoryTheory.Functor.rightDerived
add_to_sga "3 I 5.2" "more general" CategoryTheory.Functor.rightDerived
add_to_sga "4 V 2.4.2" CategoryTheory.Functor.rightDerived
add_to_sga "4 V 6.0" "more general" CategoryTheory.Functor.rightDerived
add_to_sga "4½ Arcata 1.6.5" "more general" CategoryTheory.Functor.rightDerived
add_to_sga "4½ Arcata 2.3.3" "more general" CategoryTheory.Functor.rightDerived
add_to_sga "4½ Etat_0 4.1.5" "special case" CategoryTheory.Functor.rightDerived
add_to_ega "0 11.4.3" "partial" CategoryTheory.Functor.rightDerived
add_to_ega "0 12.2.1" "more general" CategoryTheory.Functor.rightDerived
add_to_ega "0 13.2.4" "more general" CategoryTheory.Functor.rightDerived
add_to_ega "0 13.6.1" CategoryTheory.Functor.rightDerived

add_to_stacks 071I "computation using an injective resolution"
  CategoryTheory.InjectiveResolution.isoRightDerivedObj

add_to_stacks 071I "naturality of the injective-resolution computation"
  CategoryTheory.InjectiveResolution.isoRightDerivedObj_hom_naturality

end Stacks.Cohomology.SiteModules
