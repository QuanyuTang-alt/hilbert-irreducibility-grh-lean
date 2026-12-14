module

public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Products of abelian groups indexed by a smaller universe

The category `AddCommGrpCat.{u}` of abelian groups has the products indexed by every type in a
universe `v` with `UnivLE.{v, u}`: each such index type is `u`-small, so
`AddCommGrpCat.hasLimitsOfShape` applies.

## Main results

* `AddCommGrpCat.hasProducts`: the instance `HasProducts.{v} AddCommGrpCat.{u}` under
  `UnivLE.{v, u}`.

## Implementation notes

Since mathlib4#46107, `HasProducts` is a class rather than an abbreviation for
`∀ J, HasLimitsOfShape (Discrete J) C`, and Mathlib finds `HasProducts.{v} AddCommGrpCat.{u}`
only through `HasLimitsOfSize.{v, v}`. There instance search tries `AddCommGrpCat.hasLimits`
first. When the universe of the groups still contains a universe metavariable, as in the goal
`HasProducts.{v} AddCommGrpCat.{max v ?w}` met while a statement is elaborated, that unification
succeeds by postponing the constraint `v =?= max v ?w`, and elaboration fails on it once `?w` is
assigned. The instance of this file applies to such goals directly. It keeps the default priority
for that reason: at a lower priority the route through `HasLimitsOfSize` is tried first and fails
in the same way.

mathlib4#46107 added the analogous instances for schemes and locally ringed spaces, such as
`instance [UnivLE.{v, u}] : HasCoproducts.{v} Scheme.{u}`, but none for the categories of groups.
`AddCommGrpCat.hasProducts` is stated in the same way and is an upstream candidate for
`Mathlib.Algebra.Category.Grp.Limits`.
-/

@[expose] public section

open CategoryTheory Limits

universe v u

namespace AddCommGrpCat

/-- Abelian groups in a universe `u` have the products indexed by every type in a universe
`v ≤ u`. This fills a gap left by mathlib4#46107, which made `HasProducts` a class, and is an
upstream candidate for `Mathlib.Algebra.Category.Grp.Limits`. -/
instance hasProducts [UnivLE.{v, u}] : HasProducts.{v} AddCommGrpCat.{u} where

end AddCommGrpCat
