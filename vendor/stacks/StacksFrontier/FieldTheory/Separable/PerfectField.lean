module

public import Mathlib.FieldTheory.SeparablyGenerated
public import StacksFrontier.FieldTheory.Separable.Defs

/-!
# Extensions of a perfect field are separable

Every field extension of a perfect field is separable in the sense of
`Algebra.IsTranscendentalSeparable`, transcendental extensions included: a subextension of finite
type has a transcendence basis over which it is separably generated.

## Main results

* `Algebra.isTranscendentalSeparable_of_perfectField`: every extension of a perfect field is
  separable; this is Mathlib's instance, as a term with `k` and `K` explicit.
-/

@[expose] public section

/-- Every extension of a perfect field is separable in the sense of
`Algebra.IsTranscendentalSeparable`: each of its subextensions of finite type is separably
generated. This is Mathlib's instance, named so that it can be applied to explicit `k` and `K`. -/
lemma Algebra.isTranscendentalSeparable_of_perfectField (k K : Type*) [Field k] [Field K]
    [Algebra k K] [PerfectField k] : Algebra.IsTranscendentalSeparable k K :=
  inferInstance

end
