module

public import StacksFrontier.Topology.Noetherian.Defs

/-!
# Images of (locally) Noetherian spaces (Stacks 04Z8)

Stacks 04Z8: for a continuous map `f : X → Y`, (1) if `X` is Noetherian then `f(X)` is
Noetherian, and (2) if `X` is locally Noetherian and `f` is open then `f(X)` is locally
Noetherian. The full statement, both parts, is
`TopologicalSpace.NoetherianSpace.range_and_isLocallyNoetherianSpace_range`.

Part (1) is Mathlib's `TopologicalSpace.NoetherianSpace.range`. For part (2), Mathlib has no
notion of a locally Noetherian topological space, so the statement is made against the
predicate `TopologicalSpace.IsLocallyNoetherianSpace` ("every point has a Noetherian open
neighbourhood"); it is `TopologicalSpace.IsLocallyNoetherianSpace.range_of_isOpenMap`.
Openness of `f` is needed, not merely continuity: the image of a Noetherian open neighbourhood
`U` of `x` has to be an open neighbourhood of `f x` inside `Set.range f`.
-/

@[expose] public section

namespace TopologicalSpace

/-- The image of a locally Noetherian space under a continuous open map is locally
Noetherian. -/
theorem IsLocallyNoetherianSpace.range_of_isOpenMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsLocallyNoetherianSpace X)
    (f : X → Y) (hf : Continuous f) (hopen : IsOpenMap f) :
    IsLocallyNoetherianSpace (Set.range f) := by
  intro y
  obtain ⟨x, hx⟩ := y.property
  obtain ⟨U, hU_open, hx_U, hU_noeth⟩ := hX x
  -- The restricted map `g : ↥U → ↥(Set.range f)` sending `z ↦ ⟨f z.val, z.val, rfl⟩`.
  set g : ↥U → ↥(Set.range f) := fun z => ⟨f z.val, z.val, rfl⟩
  have hg_cont : Continuous g := (hf.comp continuous_subtypeVal).subtype_mk _
  -- `Set.range g` corresponds (via `Subtype.val`) to the open set `f '' U`.
  have hg_range : Set.range g = Subtype.val ⁻¹' (f '' U) := by
    ext w
    refine ⟨fun ⟨z, hz⟩ => ⟨z.val, z.property, by rw [← hz]⟩, ?_⟩
    rintro ⟨x, hxU, hfx⟩
    exact ⟨⟨x, hxU⟩, Subtype.ext hfx⟩
  refine ⟨Set.range g, ?_, ⟨⟨x, hx_U⟩, Subtype.ext hx⟩, NoetherianSpace.range _ hg_cont⟩
  rw [hg_range]
  exact (hopen U hU_open).preimage continuous_subtypeVal

/-- Local Noetherianity transfers along a homeomorphism: the image of a Noetherian open
neighbourhood is one. -/
theorem IsLocallyNoetherianSpace.of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsLocallyNoetherianSpace X) (e : X ≃ₜ Y) :
    IsLocallyNoetherianSpace Y := fun y ↦
  have h := hX (e.symm y)
  ⟨e '' h.choose, e.isOpenMap _ h.choose_spec.1,
    ⟨e.symm y, h.choose_spec.2.1, e.apply_symm_apply y⟩,
    (noetherianSpace_iff_of_homeomorph (e.image h.choose)).mp h.choose_spec.2.2⟩

/-- A continuous open surjection from a locally Noetherian space has locally Noetherian
target: the target is the range of the map, which is locally Noetherian by
`IsLocallyNoetherianSpace.range_of_isOpenMap`. -/
theorem IsLocallyNoetherianSpace.of_isOpenMap_surjective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (hX : IsLocallyNoetherianSpace X) (f : X → Y)
    (hf : Continuous f) (hopen : IsOpenMap f) (hsurj : Function.Surjective f) :
    IsLocallyNoetherianSpace Y :=
  (hX.range_of_isOpenMap f hf hopen).of_homeomorph
    ((Homeomorph.setCongr hsurj.range_eq).trans (Homeomorph.Set.univ Y))

/-- **Stacks 04Z8.** Let `f : X → Y` be a continuous map of topological spaces.
(1) If `X` is Noetherian, then `f(X)` is Noetherian.
(2) If `X` is locally Noetherian and `f` is open, then `f(X)` is locally Noetherian.

Here `f(X)` is `Set.range f` with the subspace topology. -/
@[stacks 04Z8 "Both parts: (1) is Mathlib's `TopologicalSpace.NoetherianSpace.range`, (2) is
`TopologicalSpace.IsLocallyNoetherianSpace.range_of_isOpenMap`."]
theorem NoetherianSpace.range_and_isLocallyNoetherianSpace_range {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (hf : Continuous f) :
    (NoetherianSpace X → NoetherianSpace (Set.range f)) ∧
      (IsLocallyNoetherianSpace X → IsOpenMap f → IsLocallyNoetherianSpace (Set.range f)) :=
  ⟨fun _ ↦ NoetherianSpace.range f hf,
    fun hX hopen ↦ hX.range_of_isOpenMap f hf hopen⟩

end TopologicalSpace
