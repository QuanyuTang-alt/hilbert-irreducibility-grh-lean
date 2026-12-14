module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.NumberTheory.Transcendental.Lindemann.Basic
public import StacksCore.FieldTheory.PurelyTranscendental

/-! # ℚ(π)

The real number `π` is transcendental over `ℚ`, so the simple extension `ℚ(π)` of `ℚ` is
isomorphic to the field of rational functions `ℚ(x)` and is purely transcendental over `ℚ`.

Transcendence of `π` is Lindemann's theorem, which Mathlib proves over `ℤ` as
`Real.transcendental_pi`; over `ℚ`, the field of fractions of `ℤ`, it follows by clearing
denominators.
-/

@[expose] public section

open scoped Real

open IntermediateField

/-- **Stacks 09I8**.
The real number `π` is transcendental over `ℚ`: it is not a root of any nonzero polynomial with
rational coefficients (Lindemann, *Über die Zahl π*, Math. Ann. 20 (1882), 213–225). This is
Mathlib's `Real.transcendental_pi` over `ℤ`, transferred to `ℚ` by
`IsFractionRing.isAlgebraic_iff`. -/
@[stacks 09I8]
theorem transcendental_pi : Transcendental ℚ π :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).not.mp Real.transcendental_pi

attribute [-instance] DivisionRing.toRatAlgebra

/-- **Stacks 09I8**.
Because `π` is transcendental over `ℚ`, the simple extension `ℚ(π)` is `ℚ`-algebra isomorphic to
the field of rational functions `RatFunc ℚ`. -/
@[stacks 09I8]
noncomputable def adjoinPiAlgEquivRatFunc : ℚ⟮π⟯ ≃ₐ[ℚ] RatFunc ℚ :=
  RatFunc.algEquivOfTranscendental _ transcendental_pi |>.symm

/-- **Stacks 09I8**.
The extension `ℚ(π)/ℚ` is purely transcendental, witnessed by the transcendental element `π`. -/
@[stacks 09I8]
instance purelyTranscendental_adjoinPi : PurelyTranscendental ℚ ℚ⟮π⟯ :=
  transcendental_pi.purelyTranscendental_adjoin
