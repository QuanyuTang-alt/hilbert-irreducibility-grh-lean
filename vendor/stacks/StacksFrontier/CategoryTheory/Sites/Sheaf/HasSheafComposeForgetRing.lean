module

public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite

/-!
# Forgetting commutativity of rings commutes with sheafification

On every site whose universes the universe of sections dominates, `forget₂ CommRingCat RingCat`
preserves sheafification. Together with the sheaf condition for that functor this identifies the
sheaf of rings underlying a sheafified presheaf of commutative rings with the sheafification of
the underlying presheaf of rings.

The sheaf-condition facts for the forgetful functors of rings are in
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPushforwardModules.HasSheafComposeForget`:
the corepresentability of `forget RingCat` (`RingCat.forgetCorepresentableBy`,
`RingCat.forget_isCorepresentable`), and the global instances
`Stacks.instHasSheafComposeForgetRingCat` and `Stacks.hasSheafCompose_forget₂_commRingCat`.

## Main results

* `Stacks.preservesSheafification_forget₂_commRingCat` and the instance
  `Stacks.instPreservesSheafificationForget₂CommRingCatRingCat`: on every site whose universes
  the universe of sections dominates, `forget₂ CommRingCat RingCat` preserves sheafification.

## Implementation notes

**Why `PreservesSheafification` had to be registered.** Three places in this development record
that `J.PreservesSheafification (forget₂ CommRingCat RingCat)` "does not resolve" and exhausts
the `synthInstance` heartbeat budget, and two of them discharge it by naming
`CategoryTheory.GrothendieckTopology.instPreservesSheafification` instead. That failure is one
of search order, not of mathematics, and it is created by a single Mathlib import: adding
`Mathlib.CategoryTheory.Sites.Equivalence` to a file where `infer_instance` succeeds in
milliseconds makes it time out. That module ends with a globally applicable instance deriving
`J.PreservesSheafification F` from
`((equivSmallModel C).inverse.inducedTopology J).PreservesSheafification F`, whose subgoal has
the same head as its conclusion. Search therefore recurses through `equivSmallModel`, and since
the `EssentiallySmall.{w} C` side condition leaves `w` unconstrained by the goal, each level
spends its budget unfolding `SmallModel`, `ShrinkHoms` and `smallCategorySmallModel` and
searching `UnivLE` — which is the `whnf` timeout those notes observed. An instance for this
functor specifically is tried before Mathlib's general one and ends the search at once, so the
three recorded blockers are removed for any module that imports this one.

The size hypothesis is `UnivLE.{max u v, w}` rather than nothing. Unlike the sheaf condition,
which `Stacks.hasSheafCompose_forget₂_commRingCat` obtains from limit preservation alone,
sheafification is built from colimits over the covers of the site, so `CommRingCat.{w}` must
actually admit colimits indexed by `(J.Cover X)ᵒᵖ`. The inequality is the weakest form of that,
and it is implied by `w = max u v w'`; it is supplied the way
`Stacks.ConstantSheaf.preservesColimitsOfShape_forget_addCommGrp_of_univLE` supplies the
corresponding fact for abelian groups.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace Stacks

/-- **Forgetting commutativity commutes with sheafification**, on every site whose universes the
universe of sections dominates: a morphism of presheaves of commutative rings that becomes an
isomorphism after sheafification still does so after commutativity is forgotten.

Together with `Stacks.hasSheafCompose_forget₂_commRingCat` this is what makes
`CategoryTheory.sheafifyComposeIso` and `CategoryTheory.constantCommuteCompose` available for
`forget₂ CommRingCat RingCat`, i.e. what identifies the sheaf of rings underlying a sheafified
presheaf of commutative rings with the sheafification of the underlying presheaf of rings.

This is Mathlib's instance for a functor between concrete categories preserving the relevant
multicospan limits and cover-indexed colimits, with its size conditions discharged: the two
forgetful functors to `Type` preserve limits and filtered colimits of every size, the covers of
a site form a filtered category, and `UnivLE.{max u v, w}` shrinks all four facts to the size
of the site. See the module's implementation notes for why instance search does not find it on
its own, and why `UnivLE` is needed here when the sheaf condition needs no size hypothesis. -/
theorem preservesSheafification_forget₂_commRingCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [UnivLE.{max u v, w}] :
    J.PreservesSheafification (forget₂ CommRingCat.{w} RingCat.{w}) :=
  let : HasColimitsOfSize.{max u v, max u v} CommRingCat.{w} :=
    hasColimitsOfSizeOfUnivLE.{w, w} _
  let : HasColimitsOfSize.{max u v, max u v} RingCat.{w} :=
    hasColimitsOfSizeOfUnivLE.{w, w} _
  let : PreservesFilteredColimitsOfSize.{max u v, max u v} (forget CommRingCat.{w}) :=
    preservesFilteredColimitsOfSize_of_univLE.{w, w, max u v, max u v} _
  let : PreservesFilteredColimitsOfSize.{max u v, max u v} (forget RingCat.{w}) :=
    preservesFilteredColimitsOfSize_of_univLE.{w, w, max u v, max u v} _
  let : PreservesFilteredColimitsOfSize.{max u v, max u v}
      (forget₂ CommRingCat.{w} RingCat.{w}) :=
    preservesFilteredColimitsOfSize_of_univLE.{w, w, max u v, max u v} _
  let : PreservesLimitsOfSize.{max u v, max u v} (forget CommRingCat.{w}) :=
    preservesLimitsOfSize_of_univLE.{w, w, max u v, max u v} _
  let : PreservesLimitsOfSize.{max u v, max u v} (forget RingCat.{w}) :=
    preservesLimitsOfSize_of_univLE.{w, w, max u v, max u v} _
  GrothendieckTopology.instPreservesSheafification J _

/-- `Stacks.preservesSheafification_forget₂_commRingCat`, registered as an instance.

This is the declaration that makes `infer_instance` work for
`J.PreservesSheafification (forget₂ CommRingCat RingCat)`: being an instance for this functor
specifically, it is tried before the general one of
`Mathlib.CategoryTheory.Sites.Equivalence` whose self-matching subgoal is what exhausts the
heartbeat budget. -/
instance instPreservesSheafificationForget₂CommRingCatRingCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [UnivLE.{max u v, w}] :
    J.PreservesSheafification (forget₂ CommRingCat.{w} RingCat.{w}) :=
  preservesSheafification_forget₂_commRingCat J

end Stacks

end
