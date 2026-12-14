module

public import StacksFrontier.CategoryTheory.Sites.Presheaf.AlgebraicStructure.Sheaves
public import Mathlib.CategoryTheory.Sites.Limits
public import StacksFrontier.CategoryTheory.Sites.Modules.RingedSite
public import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoi

/-!
# The ringed topos of a ringed site

A ringed topos (Stacks 01D3) is presented by a site together with an ordinary sheaf of
commutative rings on it, that is, by an `AlgebraicGeometry.RingedSite`. Its underlying topos of
sheaves of sets is `Sheaf X.J (Type w)`, and forgetting the ring operations of the structure
sheaf is composition with the forgetful functor.

## Main definitions

* `AlgebraicGeometry.RingedSite.Topos`: the underlying topos of sheaves of sets.
* `AlgebraicGeometry.RingedSite.forgetRing`: the functor forgetting the ring operations of
  a sheaf of commutative rings on the site.

## Implementation notes

The data of a ringed topos presented by a site and of a ringed site are the same: a category, a
Grothendieck topology on it and a sheaf of commutative rings. So there is one structure,
`AlgebraicGeometry.RingedSite`, which carries the tags of both notions, and the notions that are
about the topos rather than the site are declarations of the namespace
`AlgebraicGeometry.RingedSite` as well.

## References

* [Stacks, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace AlgebraicGeometry.RingedSite

/-- The underlying topos of sheaves of sets. -/
abbrev Topos (X : RingedSite.{u, v, w}) := Sheaf X.J (Type w)

/-- Forget the operations of a sheaf of commutative rings. -/
noncomputable abbrev forgetRing (X : RingedSite.{u, v, w}) :=
  sheafCompose X.J (forget CommRingCat.{w})

end AlgebraicGeometry.RingedSite

end
