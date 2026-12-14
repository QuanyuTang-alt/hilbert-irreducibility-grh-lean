module

public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import StacksCore.Tactic.StacksAttribute

/-!
# Conservative families of points, and sites with enough points

Let `(C, J)` be a site. A family of points `{p_i}_{i ∈ I}` of the site is *conservative* if a map
of sheaves of sets `φ : F ⟶ G` is an isomorphism as soon as every one of its fibres
`F_{p_i} ⟶ G_{p_i}` is; and `C` *has enough points* if some conservative family exists. This file
states both, for a family indexed by an arbitrary type in an arbitrary universe and with no
smallness condition on the family, and compares them with Mathlib's
`CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints` and
`CategoryTheory.GrothendieckTopology.HasEnoughPoints`.

## Main definitions

* `CategoryTheory.GrothendieckTopology.HasConservativeFamily`: Stacks 00YK (2), the existence of a
  conservative family of points, with no smallness condition on the family.

## Main results

* `CategoryTheory.GrothendieckTopology.isConservativeFamilyOfPoints_ofObj_iff`: Stacks 00YK (1) as
  stated in the source, for a family of points `p : ι → J.Point` indexed by an arbitrary type: its
  image `ObjectProperty.ofObj p` is a conservative family of points in Mathlib's sense
  (`ObjectProperty.IsConservativeFamilyOfPoints`) if and only if every map of sheaves of sets
  which is an isomorphism on all the fibres at the `p i` is an isomorphism.
* `CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints.hasConservativeFamily`: a
  conservative family of points witnesses `HasConservativeFamily`.
* `CategoryTheory.GrothendieckTopology.hasEnoughPoints_iff_exists_small_conservativeFamily`:
  Mathlib's `HasEnoughPoints.{w}` is `HasConservativeFamily.{w}` together with `w`-smallness of the
  family. Hence `HasConservativeFamily.of_hasEnoughPoints` in one direction, and
  `hasEnoughPoints_of_isConservativeFamilyOfPoints_ofObj` back again once the index type is
  `w`-small.

## Implementation notes

* **Part (1) is exactly Mathlib's.** `ObjectProperty.IsConservativeFamilyOfPoints`, which Mathlib
  itself tags `@[stacks 00YK "(1)"]`, presents the family as a `P : ObjectProperty J.Point` and
  asks that the fibre functors `Φ.obj.sheafFiber : Sheaf J (Type w) ⥤ Type w`, `Φ` ranging over
  `P.FullSubcategory`, jointly reflect isomorphisms. It carries no smallness instance and no
  hypothesis beyond the site itself. Presenting an indexed family `p : ι → J.Point` as
  `ObjectProperty.ofObj p` loses nothing, because `ObjectProperty.ofObj_iff` says `ofObj p` is the
  literal image `fun q ↦ ∃ i, p i = q`, and conservativity of a family depends only on the set of
  fibre functors it names, not on the indexing. `isConservativeFamilyOfPoints_ofObj_iff` states
  the source's condition for an indexed family in that form;
  `isConservativeFamilyOfPoints_iff_of_forall_iff` is the common generalization, which needs only
  that the predicate and the indexed family have the same image. So part (1) is Mathlib's notion,
  and the source's indexed-family shape is a characterisation of it, not a separate definition.
* **Part (2) is a strictly weaker hypothesis than Mathlib's.** Mathlib's
  `GrothendieckTopology.HasEnoughPoints.{w}` is not "there exists a conservative family": its field
  is `∃ P, ObjectProperty.Small.{w} P ∧ P.IsConservativeFamilyOfPoints`, i.e. there exists a
  `w`-*small* conservative family, and its docstring says so. Stacks 00YK (2) asks only for a
  conservative family. `HasConservativeFamily` below therefore drops the smallness conjunct, and
  `hasEnoughPoints_iff_exists_small_conservativeFamily` isolates the difference as exactly that
  conjunct. Whether the two agree is the question of SGA 4 IV 6.5: given a conservative family one
  wants to choose, for each non-covering sieve, one point detecting it, which yields a family
  indexed by the sieves of `C` and so is `w`-small only under a smallness hypothesis on `C`
  itself. No such reduction is proved here, and none is claimed; the implication that *is* proved
  runs from Mathlib's notion to the source's.
* The family in part (2) is existentially quantified as an `ObjectProperty (Point.{w} J)` rather
  than as an indexed family, since `∃ (ι : Type t) (p : ι → J.Point), _` would fix the index
  universe `t` and thereby impose a smallness condition of its own — the very thing part (2) does
  not ask for. Nothing is lost: `ObjectProperty.IsConservativeFamilyOfPoints.hasConservativeFamily`
  applied to `ObjectProperty.ofObj p` produces `HasConservativeFamily` from a conservative family
  indexed by an arbitrary type in an arbitrary universe.
* Fibres are taken in sheaves of sets, `Sheaf J (Type w)`, which is the source's `Sh(C)`. The
  universe `w` is a parameter throughout, as it is in Mathlib: a point of `(C, J)` relative to `w`
  is a fibre functor `C ⥤ Type w`.
* The hypothesis of part (1) is an explicit `∀ i, IsIso _` rather than an instance binder, so that
  the characterisation reads as the source's implication; `JointlyReflectIsomorphisms.isIso_iff`
  converts between the two shapes.

## References

* [Stacks 00YK](https://stacks.math.columbia.edu/tag/00YK)
  (`sites-definition-conservative`), in the section "Sites with enough points" (Stacks 00YJ).
* [SGA4], Exposé IV, 6.5.

Tags covered: 00YK.
-/

@[expose] public section

namespace CategoryTheory.GrothendieckTopology

universe w v u t

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Conservativity of a family of points depends only on the family's image: if a predicate `P` on
points and an indexed family `p` pick out the same points, then `P` is a conservative family of
points in the sense of Mathlib's `ObjectProperty.IsConservativeFamilyOfPoints` if and only if every
map of sheaves of sets `φ : F ⟶ G` which is an isomorphism on all the fibres `F_{p_i} ⟶ G_{p_i}`
is an isomorphism. -/
theorem isConservativeFamilyOfPoints_iff_of_forall_iff {ι : Type t} {p : ι → Point.{w} J}
    {P : ObjectProperty (Point.{w} J)} (hp : ∀ q, P q ↔ ∃ i, p i = q) :
    P.IsConservativeFamilyOfPoints ↔ ∀ {F G : Sheaf J (Type w)} (φ : F ⟶ G),
      (∀ i, IsIso (((p i).sheafFiber (A := Type w)).map φ)) → IsIso φ := by
  constructor
  · intro hP F G φ hφ
    rw [hP.jointlyReflectIsomorphisms_type.isIso_iff]
    rintro ⟨q, hq⟩
    obtain ⟨i, rfl⟩ := (hp q).1 hq
    exact hφ i
  · intro h
    refine ⟨⟨?_⟩⟩
    intro F G φ hinst
    exact h φ fun i ↦ hinst ⟨p i, (hp (p i)).2 ⟨i, rfl⟩⟩

/-- **Stacks 00YK (1)**, as stated in the source: a family of points `{p_i}_{i ∈ I}` of a site
`(C, J)` is *conservative* if every map of sheaves of sets `φ : F ⟶ G` which is an isomorphism on
all the fibres `F_{p_i} ⟶ G_{p_i}` is an isomorphism. For a family `p : ι → J.Point` indexed by an
arbitrary type this is Mathlib's `ObjectProperty.IsConservativeFamilyOfPoints` of its image
`ObjectProperty.ofObj p`. -/
@[stacks 00YK "(1), for a family `p : ι → J.Point` indexed by an arbitrary type, as an iff for
Mathlib's `ObjectProperty.IsConservativeFamilyOfPoints` of its image",
  sga "4 IV 6.4.1" "conservative family"]
theorem isConservativeFamilyOfPoints_ofObj_iff {ι : Type t} (p : ι → Point.{w} J) :
    (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints ↔
      ∀ {F G : Sheaf J (Type w)} (φ : F ⟶ G),
        (∀ i, IsIso (((p i).sheafFiber (A := Type w)).map φ)) → IsIso φ :=
  isConservativeFamilyOfPoints_iff_of_forall_iff (ObjectProperty.ofObj_iff p)

/-- A predicate `P` on the points of `(C, J)` and the family `Subtype.val : Subtype P → J.Point`
it indexes are conservative together. -/
theorem isConservativeFamilyOfPoints_ofObj_subtypeVal_iff (P : ObjectProperty (Point.{w} J)) :
    (ObjectProperty.ofObj (Subtype.val : Subtype P → Point.{w} J)).IsConservativeFamilyOfPoints ↔
      P.IsConservativeFamilyOfPoints :=
  (isConservativeFamilyOfPoints_ofObj_iff _).trans (isConservativeFamilyOfPoints_iff_of_forall_iff
    (fun q ↦ ⟨fun h ↦ ⟨⟨q, h⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.property⟩)).symm

/-- **Stacks 00YK (2).** A site `(C, J)` *has enough points* if there exists a conservative family
of points. No smallness is required of the family; contrast
`CategoryTheory.GrothendieckTopology.HasEnoughPoints`, which asks for a `w`-small one. -/
@[stacks 00YK "(2)", sga "4 IV 6.4.1" "enough points"]
def HasConservativeFamily (J : GrothendieckTopology C) : Prop :=
  ∃ P : ObjectProperty (Point.{w} J), P.IsConservativeFamilyOfPoints

/-- A conservative family of points, with no smallness condition, witnesses that the site has
enough points in the sense of Stacks 00YK (2). -/
theorem _root_.CategoryTheory.ObjectProperty.IsConservativeFamilyOfPoints.hasConservativeFamily
    {P : ObjectProperty (Point.{w} J)} (hP : P.IsConservativeFamilyOfPoints) :
    HasConservativeFamily.{w} J :=
  ⟨P, hP⟩

/-- Having enough points in the sense of Stacks 00YK (2) is the existence of a conservative family
of points in Mathlib's sense, with no smallness condition. -/
theorem hasConservativeFamily_iff_exists (J : GrothendieckTopology C) :
    HasConservativeFamily.{w} J ↔
      ∃ P : ObjectProperty (Point.{w} J), P.IsConservativeFamilyOfPoints :=
  Iff.rfl

/-- Mathlib's `GrothendieckTopology.HasEnoughPoints.{w}` is Stacks 00YK (2) *together with*
`w`-smallness of the conservative family: it asserts the existence of a `w`-small conservative
family, whereas the source asks only for a conservative family. -/
theorem hasEnoughPoints_iff_exists_small_conservativeFamily (J : GrothendieckTopology C) :
    HasEnoughPoints.{w} J ↔
      ∃ P : ObjectProperty (Point.{w} J), ObjectProperty.Small.{w} P ∧
        P.IsConservativeFamilyOfPoints :=
  ⟨fun _ ↦ HasEnoughPoints.exists_objectProperty J, fun h ↦ ⟨h⟩⟩

/-- A site with enough points in Mathlib's sense has enough points in the sense of
Stacks 00YK (2). -/
theorem HasConservativeFamily.of_hasEnoughPoints (J : GrothendieckTopology C)
    [HasEnoughPoints.{w} J] : HasConservativeFamily.{w} J :=
  let ⟨P, _, h⟩ := HasEnoughPoints.exists_objectProperty.{w} J
  ⟨P, h⟩

/-- A conservative family of points indexed by a `w`-small type gives Mathlib's
`GrothendieckTopology.HasEnoughPoints.{w}`, whose conservative family is required to be
`w`-small. -/
theorem hasEnoughPoints_of_isConservativeFamilyOfPoints_ofObj {ι : Type t} [Small.{w} ι]
    (p : ι → Point.{w} J) (hp : (ObjectProperty.ofObj p).IsConservativeFamilyOfPoints) :
    HasEnoughPoints.{w} J :=
  ⟨⟨ObjectProperty.ofObj p, inferInstance, hp⟩⟩

end CategoryTheory.GrothendieckTopology
