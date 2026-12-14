module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.Equivalence
-- Imported for `Stacks.SheafOfModules.coefficientSheafification`, which the instance below
-- restates for the small étale site; see the implementation notes.
public import StacksFrontier.CategoryTheory.Sites.Modules.GrothendieckAbelian
import StacksCore.Tactic.StacksAttribute

/-!
# Abelian sheaves on the small étale site admit sheafification in every coefficient universe

Étale cohomology of a scheme `X : Scheme.{u}` is computed in the category
`Sheaf X.smallEtaleTopology AddCommGrpCat.{max (u + 1) v}`, whose coefficient universe is one
step above the universe of the scheme: the small étale site `X.Etale` is a category of objects
in `Type (u + 1)` with morphisms in `Type u`, and a sheaf of abelian groups on it has sections
large enough to contain its own matching families. Mathlib's sheafification instance for the
small étale site is stated only for coefficients in `AddCommGrpCat.{u}`, because it asks the
coefficient category to be concrete over `Type u`; it therefore does not apply at the universe
in which étale cohomology lives, for any value of `v`.

This file supplies the missing instance. It is not extra mathematical content: the objects and
morphisms of the small étale site live in every coefficient universe containing `u + 1`, and
abelian sheafification exists for such a site by
`Stacks.SheafOfModules.coefficientSheafification`.

## Main results

* `AlgebraicGeometry.Scheme.hasSheafify_smallEtaleTopology`: abelian sheaves on the small étale
  site of a scheme `X : Scheme.{u}` admit sheafification, with coefficients in
  `AddCommGrpCat.{w}` for every universe `w` containing `u + 1`.

## Implementation notes

`Stacks.SheafOfModules.coefficientSheafification` already applies to the small étale site; the
instance below restates it there, and instance search finds it first, with a term whose
arguments are atomic. The term of `coefficientSheafification` at a concrete site has the site
`X.Etale`, its category instance, its topology and two `UnivLE` proofs as arguments, so Lean
abstracts it into an auxiliary `_proof_i` theorem inside every definition value containing it,
while the types of the declarations used there keep the term as it is. Where the two spellings
meet under a projection or an abbreviation (`⟶`, `Functor.obj`, `Sheaf.H`), Lean
compares them by unfolding and evaluating the functors around them. The term of
`hasSheafify_smallEtaleTopology X` is the constant applied to `X` and to `UnivLE.self`, which
Lean leaves as it is when `X` is a variable, so statements and definition values about the small
étale sites of variable schemes spell the instance the same way.

The universe condition is written `UnivLE.{max (u + 1) w, w}`, as the hypothesis of
`univLE_of_max` phrases `u + 1 ≤ w`: instance search proves it by `UnivLE.self` at the
coefficient universes `max (u + 1) v` and `u + 1`, whereas it proves `UnivLE.{u + 1, w}` by
`univLE_of_max UnivLE.self`, an application, which would be abstracted again. The coefficient
universe is a variable rather than `max (u + 1) v`: an instance concluding at `max (u + 1) v`
and tried at the coefficient universe `u + 1` leaves `v` undetermined, and that universe
constraint stays unsolved. Being tried first, the instance also answers a problem whose
coefficient universe is not yet determined, and commits it to a universe containing `u + 1`; at
the diagonal universe `u`, where Mathlib's instance applies, a proof gives the universe (or an
argument fixing it) before instance search runs.

The conclusion is written `Ab.{w}`, as in `coefficientSheafification` and in the statements of
the étale core. Lean shares one auxiliary theorem between the abstracted proofs of syntactically
the same statement, so a proof of `HasSheafify _ AddCommGrpCat` would get a theorem of its own
next to the one proving `HasSheafify _ Ab`, and the two would meet as two spellings.

The root files of the étale core import this file, so that all their statements find this
instance; see the implementation notes of
`StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianPairRestriction`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u w

namespace AlgebraicGeometry.Scheme

/-- Abelian sheaves on the small étale site of a scheme `X : Scheme.{u}` admit sheafification,
for coefficients in `AddCommGrpCat.{w}` with `w` any universe containing `u + 1` (the hypothesis
`UnivLE.{max (u + 1) w, w}`; see the implementation notes for this spelling).

The small étale site `X.Etale` has objects in `Type (u + 1)` and morphisms in `Type u`, both
contained in the coefficient universe, so `Stacks.SheafOfModules.coefficientSheafification`
applies. Mathlib's instance for this site covers only `AddCommGrpCat.{u}`, which is never the
universe in which étale cohomology of `X` is computed.

Not an instance: instance search takes sheafification from Mathlib's plus construction
(`CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover`)
where it applies, and it does not reach this coefficient universe here: above the universe of the
site it needs the forgetful functor of `AddCommGrpCat` to preserve filtered colimits of a smaller
size, which Mathlib does not provide. Use this theorem explicitly, with its universes written. -/
theorem hasSheafify_smallEtaleTopology (X : Scheme.{u}) [UnivLE.{max (u + 1) w, w}] :
    HasSheafify X.smallEtaleTopology Ab.{w} :=
  have : UnivLE.{u, w} := UnivLE.trans.{u, u + 1, w}
  Stacks.SheafOfModules.coefficientSheafification X.smallEtaleTopology

end AlgebraicGeometry.Scheme

end
