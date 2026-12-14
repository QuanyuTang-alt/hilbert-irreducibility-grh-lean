module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import StacksCore.Tactic.EgaSgaAttribute

/-!
# The homology functor preserves colimits of a shape with exact colimits

In an abelian category with colimits of shape `J` which are exact, taking homology commutes with
those colimits: both for short complexes and, in each degree, for homological complexes of any
shape.

For short complexes this is a Mathlib instance: `ShortComplex.homologyFunctor` preserves colimits
of shape `J` (in `Mathlib/CategoryTheory/Abelian/GrothendieckCategory/HomologyFunctorAccessible`).
Mathlib also has an instance saying that `HomologicalComplex.shortComplexFunctor` preserves the
colimits that exist. This file combines the two for homological complexes. Mathlib states the
homological-complex case only for filtered colimits in a Grothendieck abelian category (through
`Functor.IsCardinalAccessible`), so the statement here, for any shape with exact colimits in any
abelian category, is a candidate for upstreaming next to those instances.

## Main results

* `Stacks.HomologyColimit.preservesColimitsOfShape_homologyFunctor`: the degree-`i` homology
  functor on complexes of any shape `c` preserves colimits of shape `J`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v

namespace Stacks.HomologyColimit

variable {A : Type v} [Category.{w} A]

section

variable [Abelian A]

/-- The degree-`i` homology of a homological complex commutes with colimits of shape `J` when
those are exact. -/
@[ega "III 1.1.6" "more general"]
lemma preservesColimitsOfShape_homologyFunctor {J : Type*} [Category J]
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] {ι : Type*} (c : ComplexShape ι)
    (i : ι) :
    PreservesColimitsOfShape J (HomologicalComplex.homologyFunctor A c i) :=
  preservesColimitsOfShape_of_natIso (HomologicalComplex.homologyFunctorIso A c i).symm

end

end Stacks.HomologyColimit

end
