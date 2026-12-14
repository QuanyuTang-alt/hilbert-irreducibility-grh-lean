module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsTensor
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposModules
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import StacksCore.Tactic.StacksAttribute

/-! # Change of rings preserves local isomorphisms, and base change of a tensor product sheaf

Let `θ : A₁ ⟶ A₂` be a morphism of presheaves of commutative rings on a site `(C, J)` whose
underlying presheaves of rings are both sheaves. The change-of-rings functor
`Stacks.PresheafOfModules.ChangeOfRings.changeOfRings θ`, i.e. `G ↦ A₂ ⊗_{p,A₁} G`, carries a
*local isomorphism* of presheaves of `A₁`-modules — a morphism which sheafification inverts,
equivalently one which is locally injective and locally surjective — to a local isomorphism of
presheaves of `A₂`-modules. This is the fact that makes extension of scalars for *sheaves* of
modules compatible with sheafification, and with it the sheaf-level base change of a tensor
product follows from the presheaf-level one of
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsTensor`:

`A₂ ⊗_{A₁} (F ⊗_{A₁} G) ≅ (A₂ ⊗_{A₁} F) ⊗_{A₂} (A₂ ⊗_{A₁} G)` for sheaves of `A₁`-modules.

This is step 4 of the chain of bijections recorded in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InverseImageTensor`, at the level of sheaves:
the pullback of Stacks 03D6 part (2) is the inverse image followed by extension of scalars, so
this says the second half of that pullback is monoidal.

## Main definitions

* `Stacks.PresheafOfModules.ChangeOfRings.sheafifyChangeOfRingsAdjunction`: change of rings
  followed by sheafification is left adjoint to restriction of scalars of the underlying
  presheaf of modules of a sheaf.
* `Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsUnit`: the change-of-rings image of a
  unit of the sealed sheafification `Stacks.SheafOfModules.Tensor.sheafification`.
* `Stacks.Sheaves.RingedToposModules.extendScalarsSheafifyIso`: extension of scalars for
  sheaves of modules computes the sheafification of a change of rings, i.e.
  `(A₂ ⊗_{p,A₁} P)^# ≅ A₂ ⊗_{A₁} P^#`, for the sealed sheafification.
* `Stacks.Sheaves.RingedToposModules.sheafificationExtendScalarsAdjunction`: Mathlib's
  sheafification followed by extension of scalars is left adjoint to restriction of scalars
  along `θ` of the underlying presheaf of modules of a sheaf.
* `Stacks.Sheaves.RingedToposModules.changeOfRingsCompSheafificationIso`: **change of rings
  commutes with Mathlib's sheafification**, as a natural isomorphism
  `changeOfRings θ ⋙ (-)^# ≅ (-)^# ⋙ extendScalars` for `PresheafOfModules.sheafification`:
  the comparison of two left adjoints of restriction of scalars along `θ`.
* `Stacks.Sheaves.RingedToposModules.extendScalarsTensorIso`: **base change of a tensor
  product of sheaves of modules**, `A₂ ⊗_{A₁} (F ⊗_{A₁} G) ≅ (A₂ ⊗_{A₁} F) ⊗_{A₂}
  (A₂ ⊗_{A₁} G)`.

## Main results

* `Stacks.PresheafOfModules.ChangeOfRings.localIso_changeOfRings_map`: change of rings preserves
  local isomorphisms.
* `Stacks.PresheafOfModules.ChangeOfRings.localIso_iff_isIso_sheafification`: a morphism of
  presheaves of modules is a local isomorphism if and only if sheafification inverts it. This is
  Mathlib's `PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms`, read at
  one morphism.
* `Stacks.PresheafOfModules.ChangeOfRings.localIso_sheafificationUnit`: the unit of Mathlib's
  sheafification of presheaves of modules is a local isomorphism. For the sealed sheafification
  this is `Stacks.SheafOfModules.Tensor.W_sheafificationForgetAdjunction_unit_app`.
* `Stacks.Sheaves.RingedToposModules.extendScalarsSheafifyIso_hom_eq`: the defining equation of
  `extendScalarsSheafifyIso`, the sealed sheafification of `changeOfRingsUnit`.
* `Stacks.Sheaves.RingedToposModules.extendScalarsSheafifyIso_naturality`: the comparison of
  `extendScalarsSheafifyIso` is natural in the presheaf of modules, by
  `sheafifyMap_changeOfRings_unit_square`, the same square with every functor spelled out.
* `Stacks.Sheaves.RingedToposModules.homEquiv_changeOfRingsCompSheafificationIso_hom_app_comp`:
  the characterisation of `changeOfRingsCompSheafificationIso` by transposes along the two
  composite adjunctions.

## Implementation notes

The proof that change of rings preserves local isomorphisms is by the universal property, not
by a computation on sections, and in particular it does not redo the work of Tag 05NA. A
morphism `g` is inverted by sheafification exactly when precomposition with `g` is bijective on
morphisms into every sheaf of modules, and the composite functor `sheafification ∘ changeOfRings`
is a left adjoint whose right adjoint takes values in presheaves of modules which are sheaves —
restriction of scalars does not change the underlying presheaf of abelian groups. So
`Adjunction.homEquiv_naturality_left` turns precomposition with the change-of-rings image of `u`
into precomposition with `u` itself, which is bijective into a sheaf by Mathlib's
`PresheafOfModules.homEquivOfIsLocallyBijective`; `CategoryTheory.isIso_of_coyoneda_map_bijective`
then concludes.

The sheafification in `Stacks.Sheaves.RingedToposModules.extendScalarsSheafifyIso` and in the
base change of a tensor product is the sealed `Stacks.SheafOfModules.Tensor.sheafification` over
`⟨A, Presheaf.isSheaf_of_isSheaf_comp _ A (forget₂ CommRingCat RingCat) h⟩`, the one that both
`Stacks.Sheaves.RingedToposModules.extendScalars` (through its spelling
`Stacks.Sheaves.RingedToposModules.commRingSheafification`) and the tensor product of sheaves of
modules `Stacks.SheafOfModules.Tensor.sheafTensor` end with. So the two ends of
`Stacks.Sheaves.RingedToposModules.extendScalarsTensorIso` are definitionally the sealed
sheafification of the objectwise tensor product over `A₁` and over `A₂`, and the comparison is
`extendScalarsSheafifyIso` inverted, the sheafification of the presheaf-level base change and the
comparison `Stacks.SheafOfModules.Tensor.sheafificationTensorUnitIso` of Tag 05NA for the sealed
sheafification, with no comparison between two sheafifications. The units used are those of
`Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction`, whose target is the underlying
presheaf of modules `.val` of a sheafification itself, so that
`Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsUnit` and the tensor product of two units
land in the spelling the tensor product sheaf is built from.

`Stacks.Sheaves.RingedToposModules.changeOfRingsCompSheafificationIso` identifies change of
rings followed by Mathlib's sheafification `PresheafOfModules.sheafification` with Mathlib's
sheafification followed by extension of scalars. Mathlib's sheafification is the one along which
the monoidal structure on sheaves of modules is localized
(`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ChangeOfRingsMonoidal`) and which sheafifies the
sectionwise complexes of `StacksFrontier.Cotangent.SheavesOfRings.SectionwiseTowerSheafification`,
whereas extension of scalars ends in the sealed one. The comparison is built from neither
sheafification: it is the comparison of two left adjoints of one functor, forgetting that a sheaf
of modules is a sheaf followed by restriction of scalars along `θ`. It is sealed with
`@[no_expose]` (importing modules see a constant without a value), because the comparison of two
left adjoints is built from `CategoryTheory.conjugateEquiv` and unfolding it brings in the units
and counits of both adjunctions, Mathlib's sheafification among them; it is used through its
characterisation
`Stacks.Sheaves.RingedToposModules.homEquiv_changeOfRingsCompSheafificationIso_hom_app_comp`.

`Stacks.SheafOfModules.Tensor.ringSheaf ⟨A, _⟩` and
`Stacks.Sheaves.RingedToposModules.commRingSheaf J A h` are two names for the sheaf of rings
`⟨A ⋙ forget₂ CommRingCat RingCat, h⟩`, the first one after unfolding a definition; the
crossing between them is a term-level coercion, which checks at default transparency.

The tensor product of sheaves of modules used here is `Stacks.SheafOfModules.Tensor.sheafTensor`,
the sheafification of the objectwise tensor product.

## References

* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Stacks.Sheaves.RingedToposModules

universe w v u

/-! ## Local isomorphisms and change of rings -/

namespace Stacks.PresheafOfModules.ChangeOfRings

section LocalIso

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]

/-- A morphism of presheaves of modules over a presheaf of commutative rings whose underlying
presheaf of rings is a sheaf is a local isomorphism — i.e. locally bijective on the underlying
presheaves of abelian groups — if and only if sheafification inverts it. -/
theorem localIso_iff_isIso_sheafification {A : Cᵒᵖ ⥤ CommRingCat.{w}}
    (h : Presheaf.IsSheaf J (ringPresheaf A))
    {P Q : PresheafOfModules.{w} (ringPresheaf A)} (g : P ⟶ Q) :
    J.W ((PresheafOfModules.toPresheaf (ringPresheaf A)).map g) ↔
      IsIso ((PresheafOfModules.sheafification (R := commRingSheaf J A h) (𝟙 _)).map g) := by
  have e := PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
    (J := J) (𝟙 (commRingSheaf J A h).obj)
  have key : (J.W.inverseImage (PresheafOfModules.toPresheaf (commRingSheaf J A h).obj)) g ↔
      ((MorphismProperty.isomorphisms (SheafOfModules.{w} (commRingSheaf J A h))).inverseImage
        (PresheafOfModules.sheafification (R := commRingSheaf J A h) (𝟙 _))) g := by rw [e]
  exact key

/-- The unit of the sheafification of presheaves of modules is a local isomorphism: on
underlying presheaves of abelian groups it is the sheafification unit. -/
theorem localIso_sheafificationUnit {A : Cᵒᵖ ⥤ CommRingCat.{w}}
    (h : Presheaf.IsSheaf J (ringPresheaf A)) (P : PresheafOfModules.{w} (ringPresheaf A)) :
    J.W ((PresheafOfModules.toPresheaf (ringPresheaf A)).map
      ((PresheafOfModules.sheafificationAdjunction
        (R := commRingSheaf J A h) (𝟙 _)).unit.app P)) := by
  rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
  exact J.W_toSheafify _

/-- Change of rings along `θ : A₁ ⟶ A₂` followed by sheafification of presheaves of
`A₂`-modules is left adjoint to restriction of scalars of the underlying presheaf of modules of
a sheaf: the composite of the adjunction of Tag 03CU with the sheafification adjunction. -/
def sheafifyChangeOfRingsAdjunction {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
    (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂)) :
    changeOfRings θ ⋙
        PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _) ⊣
      (SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
          PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)) ⋙
        restrictScalars θ :=
  (changeOfRingsAdjunction θ).comp
    (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂) (𝟙 _))

/-- **Change of rings preserves local isomorphisms.** If `u` is a morphism of presheaves of
`A₁`-modules which sheafification inverts, then `A₂ ⊗_{p,A₁} u` is a morphism of presheaves of
`A₂`-modules which sheafification inverts. Equivalently, `sheafification ∘ changeOfRings θ`
factors through sheafification of presheaves of `A₁`-modules, which is what makes extension of
scalars for sheaves of modules compatible with sheafification. -/
theorem localIso_changeOfRings_map {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
    (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))
    {P Q : PresheafOfModules.{w} (ringPresheaf A₁)} (u : P ⟶ Q)
    (hu : J.W ((PresheafOfModules.toPresheaf (ringPresheaf A₁)).map u)) :
    J.W ((PresheafOfModules.toPresheaf (ringPresheaf A₂)).map ((changeOfRings θ).map u)) := by
  have := hu.isLocallyInjective
  have := hu.isLocallySurjective
  have key : IsIso ((changeOfRings θ ⋙
      PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map u) := by
    let adj := sheafifyChangeOfRingsAdjunction θ h₂
    refine isIso_of_coyoneda_map_bijective _ fun T ↦ ?_
    have hsheaf : Presheaf.IsSheaf J
        (((SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
          PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)) ⋙
            restrictScalars θ).obj T).presheaf := T.isSheaf
    let ψ := PresheafOfModules.homEquivOfIsLocallyBijective (f := u) hsheaf
    have hcomp : (fun (x : _ ⟶ T) ↦ (changeOfRings θ ⋙
        PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map u ≫ x) =
          (adj.homEquiv P T).symm ∘ ψ ∘ (adj.homEquiv Q T) := by
      funext x
      refine ((Equiv.symm_apply_eq _).2 ?_).symm
      rw [adj.homEquiv_naturality_left u x]
      rfl
    rw [hcomp]
    exact (adj.homEquiv P T).symm.bijective.comp
      (ψ.bijective.comp (adj.homEquiv Q T).bijective)
  rw [localIso_iff_isIso_sheafification h₂]
  exact key

variable {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))

/-- The change-of-rings image of the unit of the sealed sheafification of a presheaf of
`A₁`-modules, with the forgetful functor as right adjoint: a morphism into the change of rings of
the underlying presheaf of modules of the associated sheaf. -/
def changeOfRingsUnit (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    (changeOfRings θ).obj P ⟶ (changeOfRings θ).obj
      ((Stacks.SheafOfModules.Tensor.sheafification
        ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).obj P).val :=
  (changeOfRings θ).map
    ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
      ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).unit.app P)

/-- The sealed sheafification of presheaves of `A₂`-modules inverts the change-of-rings image of
a sheafification unit. -/
theorem isIso_sheafification_map_changeOfRingsUnit
    (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    IsIso ((Stacks.SheafOfModules.Tensor.sheafification
      ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
        (changeOfRingsUnit θ h₁ P)) :=
  (Stacks.SheafOfModules.Tensor.isIso_sheafification_map_iff _).mpr
    ((localIso_iff_isIso_sheafification h₂ _).mp (localIso_changeOfRings_map θ h₂ _
      (Stacks.SheafOfModules.Tensor.W_sheafificationForgetAdjunction_unit_app
        ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩ P)))

end LocalIso

end Stacks.PresheafOfModules.ChangeOfRings

/-! ## Base change of a tensor product of sheaves of modules -/

namespace Stacks.Sheaves.RingedToposModules

open Stacks.PresheafOfModules.ChangeOfRings

section ExtendScalars

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))

/-- **Extension of scalars commutes with sheafification.** The sheafification of the
change-of-rings presheaf `A₂ ⊗_{p,A₁} P` is the extension of scalars of the sheafification of
`P`: `(A₂ ⊗_{p,A₁} P)^# ≅ A₂ ⊗_{A₁} P^#`, for the sealed sheafification
`Stacks.SheafOfModules.Tensor.sheafification` on both sides. It is the sheafification of
`Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsUnit`. -/
def extendScalarsSheafifyIso (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    (Stacks.SheafOfModules.Tensor.sheafification
        ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).obj
        ((changeOfRings θ).obj P) ≅
      (extendScalars J θ h₁ h₂).obj
        ((Stacks.SheafOfModules.Tensor.sheafification
          ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).obj P) :=
  @asIso _ _ _ _ _ (isIso_sheafification_map_changeOfRingsUnit θ h₁ h₂ P)

/-- **The sheafification comparison for a base change is the sheafification of
`changeOfRingsUnit`.** `extendScalarsSheafifyIso` is by construction `asIso` of that morphism, so
this is its defining equation, needed because the comparison of a tensor product uses it
*inverted*. -/
theorem extendScalarsSheafifyIso_hom_eq (P : PresheafOfModules.{w} (ringPresheaf A₁)) :
    (extendScalarsSheafifyIso θ h₁ h₂ P).hom =
      (Stacks.SheafOfModules.Tensor.sheafification
        ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
        (changeOfRingsUnit θ h₁ P) :=
  rfl

/-- **The square of sheafified change-of-rings maps behind the naturality of
`Stacks.Sheaves.RingedToposModules.extendScalarsSheafifyIso`.** Both sides are the sealed
sheafification `Stacks.SheafOfModules.Tensor.sheafification` of the change-of-rings image of a
composite of two morphisms of presheaves of modules, and the two composites agree by naturality
of the unit of `Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction`. Stated with every
functor spelled out, so that no `rw` has to see through a composite. -/
theorem sheafifyMap_changeOfRings_unit_square
    {P Q : PresheafOfModules.{w} (ringPresheaf A₁)} (u : P ⟶ Q) :
    (Stacks.SheafOfModules.Tensor.sheafification
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
            ((changeOfRings θ).map u) ≫
          (Stacks.SheafOfModules.Tensor.sheafification
            ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
            ((changeOfRings θ).map ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
              ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat)
                h₁⟩).unit.app Q)) =
      (Stacks.SheafOfModules.Tensor.sheafification
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
            ((changeOfRings θ).map ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
              ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat)
                h₁⟩).unit.app P)) ≫
          (Stacks.SheafOfModules.Tensor.sheafification
            ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
            ((changeOfRings θ).map
              (((Stacks.SheafOfModules.Tensor.sheafification
                ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat)
                  h₁⟩).map u).val)) :=
  (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    ((congrArg (Stacks.SheafOfModules.Tensor.sheafification
        ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
      ((CategoryTheory.Functor.map_comp (changeOfRings θ) _ _).symm.trans
        ((congrArg (changeOfRings θ).map
            ((Stacks.SheafOfModules.Tensor.sheafificationForgetAdjunction
              ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat)
                h₁⟩).unit_naturality u).symm).trans
          (CategoryTheory.Functor.map_comp (changeOfRings θ) _ _)))).trans
      (CategoryTheory.Functor.map_comp _ _ _))

/-- **The comparison isomorphism of `extendScalarsSheafifyIso` is natural.** This is
`sheafifyMap_changeOfRings_unit_square`, read through the definitions of extension of scalars
and of the comparison isomorphism. -/
theorem extendScalarsSheafifyIso_naturality
    {P Q : PresheafOfModules.{w} (ringPresheaf A₁)} (u : P ⟶ Q) :
    (Stacks.SheafOfModules.Tensor.sheafification
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
          ((changeOfRings θ).map u) ≫ (extendScalarsSheafifyIso θ h₁ h₂ Q).hom =
      (extendScalarsSheafifyIso θ h₁ h₂ P).hom ≫
        (extendScalars J θ h₁ h₂).map
          ((Stacks.SheafOfModules.Tensor.sheafification
            ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).map u) :=
  sheafifyMap_changeOfRings_unit_square θ h₁ h₂ u

/-- The sheafification adjunction followed by `extendRestrictScalarsAdjunction`, an adjunction
for `PresheafOfModules.sheafification ⋙ extendScalars J θ h₁ h₂`, with its right adjoint written
as the right adjoint of the change-of-rings adjunction followed by the sheafification adjunction.
The two spellings agree by the definitions of the restrictions of scalars involved: restricting
scalars along `θ` and then forgetting that a sheaf of modules is a sheaf is forgetting and then
restricting scalars along `θ`, and restriction of scalars along an identity changes nothing.
Spelling the right adjoint so is what lets `changeOfRingsCompSheafificationIso` compare two left
adjoints of one functor. -/
noncomputable def sheafificationExtendScalarsAdjunction :
    PresheafOfModules.sheafification (R := commRingSheaf J A₁ h₁) (𝟙 _) ⋙
        extendScalars J θ h₁ h₂ ⊣
      (SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙ PresheafOfModules.restrictScalars (𝟙 _)) ⋙
        Stacks.PresheafOfModules.ChangeOfRings.restrictScalars θ :=
  (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₁ h₁) (𝟙 _)).comp
    (extendRestrictScalarsAdjunction J θ h₁ h₂)

/-- **Change of rings commutes with sheafification.** Sheafifying, with Mathlib's
`PresheafOfModules.sheafification`, the change of rings `A₂ ⊗_{p,A₁} P` of a presheaf of
`A₁`-modules is extending the scalars of the sheafification of `P`. Both functors are left
adjoint to restriction of scalars along `θ` of the underlying presheaf of modules: the first by
the change-of-rings adjunction followed by the sheafification adjunction, the second by
`sheafificationExtendScalarsAdjunction`. This is the comparison of the two left adjoints,
`CategoryTheory.Adjunction.leftAdjointUniq`.

It is sealed with `@[no_expose]` (importing modules see a constant without a value) and is used
through the characterisation `homEquiv_changeOfRingsCompSheafificationIso_hom_app_comp` instead
of its body. -/
@[no_expose]
noncomputable def changeOfRingsCompSheafificationIso :
    Stacks.PresheafOfModules.ChangeOfRings.changeOfRings θ ⋙
        PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _) ≅
      PresheafOfModules.sheafification (R := commRingSheaf J A₁ h₁) (𝟙 _) ⋙
        extendScalars J θ h₁ h₂ :=
  Adjunction.leftAdjointUniq
    ((Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction θ).comp
      (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂) (𝟙 _)))
    (sheafificationExtendScalarsAdjunction θ h₁ h₂)

/-- The defining equation of `changeOfRingsCompSheafificationIso`: the comparison of the two left
adjoints. -/
theorem changeOfRingsCompSheafificationIso_def :
    changeOfRingsCompSheafificationIso θ h₁ h₂ =
      (Adjunction.leftAdjointUniq
        ((Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction θ).comp
          (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂) (𝟙 _)))
        (sheafificationExtendScalarsAdjunction θ h₁ h₂) :
        Stacks.PresheafOfModules.ChangeOfRings.changeOfRings θ ⋙
            PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _) ≅
          PresheafOfModules.sheafification (R := commRingSheaf J A₁ h₁) (𝟙 _) ⋙
            extendScalars J θ h₁ h₂) :=
  (rfl)

/-- **The transposes through `changeOfRingsCompSheafificationIso`.** A map `ψ` out of the
extension of scalars of the sheafification of `P`, precomposed with
`changeOfRingsCompSheafificationIso`, has the same transpose along the change-of-rings adjunction
followed by the sheafification adjunction as `ψ` has along the sheafification adjunction followed
by `extendRestrictScalarsAdjunction`: the defining property
`CategoryTheory.Adjunction.homEquiv_leftAdjointUniq_hom_app` of the comparison of two left
adjoints. -/
theorem homEquiv_changeOfRingsCompSheafificationIso_hom_app_comp
    (P : PresheafOfModules.{w} (ringPresheaf A₁)) {M : SheafOfModules.{w} (commRingSheaf J A₂ h₂)}
    (ψ : (extendScalars J θ h₁ h₂).obj
      ((PresheafOfModules.sheafification (R := commRingSheaf J A₁ h₁) (𝟙 _)).obj P) ⟶ M) :
    ((Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsAdjunction θ).comp
        (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₂ h₂) (𝟙 _))).homEquiv
        P M ((changeOfRingsCompSheafificationIso θ h₁ h₂).hom.app P ≫ ψ) =
      ((PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₁ h₁) (𝟙 _)).comp
        (extendRestrictScalarsAdjunction J θ h₁ h₂)).homEquiv P M ψ := by
  rw [Adjunction.homEquiv_naturality_right, changeOfRingsCompSheafificationIso_def,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  exact (Adjunction.homEquiv_unit
    ((PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J A₁ h₁) (𝟙 _)).comp
      (extendRestrictScalarsAdjunction J θ h₁ h₂)) P M ψ).symm

/-- **Base change of a tensor product of sheaves of modules.** Extension of scalars along a
morphism `θ : A₁ ⟶ A₂` of presheaves of commutative rings whose underlying presheaves of rings
are sheaves carries the tensor product sheaf over `A₁` to the tensor product sheaf over `A₂`:
`A₂ ⊗_{A₁} (F ⊗_{A₁} G) ≅ (A₂ ⊗_{A₁} F) ⊗_{A₂} (A₂ ⊗_{A₁} G)`.

It is `extendScalarsSheafifyIso` inverted, followed by the sheafification of
`Stacks.PresheafOfModules.ChangeOfRings.changeOfRingsTensorObjIso` and by the comparison
`Stacks.SheafOfModules.Tensor.sheafificationTensorUnitIso` of Tag 05NA. Extension of scalars and
the tensor product sheaf end in the same sealed sheafification
`Stacks.SheafOfModules.Tensor.sheafification`, so the three meet on the nose.

This is step 4 of the chain of Tag 03EL at the level of sheaves of modules. -/
def extendScalarsTensorIso (F G : SheafOfModules.{w} (commRingSheaf J A₁ h₁)) :
    (extendScalars J θ h₁ h₂).obj ((((Stacks.SheafOfModules.Tensor.sheafTensor ⟨A₁,
        Presheaf.isSheaf_of_isSheaf_comp _ A₁
        (forget₂ CommRingCat RingCat) h₁⟩).obj F).obj G))
      ≅
      (((Stacks.SheafOfModules.Tensor.sheafTensor ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂
        (forget₂ CommRingCat RingCat) h₂⟩).obj ((extendScalars J θ h₁ h₂).obj F)).obj
            ((extendScalars J θ h₁ h₂).obj G)) :=
  (extendScalarsSheafifyIso θ h₁ h₂ (F.val ⊗ G.val)).symm ≪≫
    (Stacks.SheafOfModules.Tensor.sheafification
      ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).mapIso
        (changeOfRingsTensorObjIso θ F.val G.val) ≪≫
    Stacks.SheafOfModules.Tensor.sheafificationTensorUnitIso
      ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩
      ((changeOfRings θ).obj F.val) ((changeOfRings θ).obj G.val)

end ExtendScalars

end Stacks.Sheaves.RingedToposModules

end
