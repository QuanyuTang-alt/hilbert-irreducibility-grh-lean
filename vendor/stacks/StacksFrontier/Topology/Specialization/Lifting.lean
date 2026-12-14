module

public import Mathlib.Topology.Inseparable
import StacksCore.Tactic.EgaSgaAttribute

/-!
# Lifting specializations and generalizations along a map

## Main results

* `specializingMap_iff_forall_exists_specializes`, `generalizingMap_iff_forall_exists_specializes`
  (Stacks 0063): the Stacks project's conditions that specializations, resp. generalizations, lift
  along a map are Mathlib's `SpecializingMap` and `GeneralizingMap`.
-/

@[expose] public section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Stacks 0063**, as stated in the source: specializations lift along `f : X → Y` if for every
`y' ⤳ y` in `Y` and every `x' : X` with `f x' = y'` there is a specialization `x' ⤳ x` in `X`
with `f x = y`. This is Mathlib's `SpecializingMap f`. -/
@[stacks 0063 "specializations lift along `f`, as an iff for Mathlib's `SpecializingMap`",
  ega "II 7.2.1"]
theorem specializingMap_iff_forall_exists_specializes (f : X → Y) :
    SpecializingMap f ↔
      ∀ ⦃x' : X⦄ ⦃y' y : Y⦄, f x' = y' → y' ⤳ y → ∃ x : X, x' ⤳ x ∧ f x = y :=
  ⟨fun h _ _ _ hfx hsp => h (hfx ▸ hsp), fun h _ _ hab => h rfl hab⟩

/-- **Stacks 0063**, as stated in the source: generalizations lift along `f : X → Y` if for every
`y' ⤳ y` in `Y` and every `x : X` with `f x = y` there is a generalization `x' ⤳ x` in `X` with
`f x' = y'`. This is Mathlib's `GeneralizingMap f`. -/
@[stacks 0063 "generalizations lift along `f`, as an iff for Mathlib's `GeneralizingMap`",
  ega "IV 2.3.4"]
theorem generalizingMap_iff_forall_exists_specializes (f : X → Y) :
    GeneralizingMap f ↔
      ∀ ⦃x : X⦄ ⦃y' y : Y⦄, f x = y → y' ⤳ y → ∃ x' : X, x' ⤳ x ∧ f x' = y' :=
  ⟨fun h _ _ _ hfx hsp => h (hfx ▸ hsp), fun h _ _ hab => h rfl hab⟩
