module

public import StacksFrontier.AlgebraicGeometry.Curves.BombieriStepanov.Local
public import StacksFrontier.AlgebraicGeometry.Divisors.MultiplePointLength
public import StacksFrontier.AlgebraicGeometry.Divisors.TwistDivisible.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.TwistSectionMinimality
public import StacksFrontier.AlgebraicGeometry.ProperCohomologyFinite.OverFieldProper
public import StacksFrontier.AlgebraicGeometry.CurveLocalRing.Basic
public import StacksFrontier.NumberTheory.BombieriStepanov.Riemann

/-!
# Two functions with consecutive pole orders at a point of a proper curve

Let `X` be a proper curve over a field `k`, with a discrete valuation ring as local ring at every
closed point, and let `P₀` be a closed point of degree one. Then `X ∖ {P₀}` is affine
(the inner claim of Stacks, Tag 0A27), so the function field is the
fraction field of `A = Γ(X ∖ {P₀}, 𝒪_X)`. Write a uniformizer at `P₀` as `a / b` with `a, b ∈ A`.
Both have no pole outside `P₀`. Zeros are bounded by poles, so their orders at `P₀` are `≤ 0`;
they differ by one, so the pole orders are `e` and `e + 1` for some `e`. Riemann's inequality
`#L(o P₀) ≥ q ^ (o + 1 - e²)` follows (`Stacks.BombieriStepanov.pow_le_natCard_poleSpace`).

## Main results

* `Stacks.BombieriStepanov.zero_le_ord_germToFunctionField`: a section over an open `U` has no
  pole at the points of `U`.
* `Stacks.BombieriStepanov.exists_consecutive_poleOrders`: the two functions.
* `Stacks.BombieriStepanov.exists_pow_le_natCard_poleSpace`: Riemann's inequality at `P₀`, with
  some constant.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Order

universe u

namespace Stacks.BombieriStepanov

/-- **The inner claim of [Stacks, Tag 0A27].** Let `Y` be a proper curve over a field `k` and let
`y` be a closed point of `Y` at which `𝒪_{Y,y}` is a discrete valuation ring. Then `Y ∖ {y}` is an
affine open. -/
private theorem affineComplementOfClosedPoint (k : Type u) [Field k]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (.of k)) [IsLocallyNoetherian Y] [IsIntegral Y]
    (hq : IsProper q) (hc : IsCurve k q) {y : Y} (hy : IsClosed ({y} : Set Y))
    [IsDiscreteValuationRing (Y.presheaf.stalk y)] :
    IsAffineOpen (⟨({y} : Set Y)ᶜ, hy.isOpen_compl⟩ : Y.Opens) := by
  have _ : IsProper q := hq
  have _ : _root_.SheafOfModules.IsCoherent (_root_.SheafOfModules.unit Y.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  have _ : FiniteDimensional k
      (cohomologyOverField k q (_root_.SheafOfModules.unit Y.ringCatSheaf) 1) :=
    finiteDimensional_cohomologyOverField_of_isProper k q
      (_root_.SheafOfModules.unit Y.ringCatSheaf) 1
  exact Stacks.Divisors.isAffineOpen_compl_singleton_of_mem_range_of_finrank q hq hc hy
    (fun p => Stacks.Divisors.mem_range_sectionsMap_invertibleSheafMap_of_notMem_nonvanishingChart
      k q hq hc hy p)
    (d := Module.finrank k
      (cohomologyOverField k q (_root_.SheafOfModules.unit Y.ringCatSheaf) 1) + 1)
    (N := Module.finrank k
      (cohomologyOverField k q (_root_.SheafOfModules.unit Y.ringCatSheaf) 1))
    (Nat.lt_succ_self _) (finrank_cohomologyOverField_multiplePoint_ge k q hq hc hy _)

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- A section over an open `U` has no pole at the points of `U`. -/
theorem zero_le_ord_germToFunctionField {U : X.Opens} [Nonempty U] {x : X} (hxU : x ∈ U)
    (a : Γ(X, U)) : 0 ≤ X.ord (X.germToFunctionField U a) x := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := Scheme.ord_le_smul hxU ha (1 : X.functionField)
  rw [Scheme.ord_one, Pi.zero_apply] at h
  refine h.trans_eq ?_
  rw [Algebra.smul_def, mul_one]
  rfl

variable (hdvr : ∀ x : X, coheight x = 1 → IsDiscreteValuationRing (X.presheaf.stalk x))
  (k : Type u) [Field k] (p : X ⟶ Spec (.of k)) [IsProper p] [IsCurve k p]

/-- **Two functions of consecutive pole orders.** At a closed point `P₀` of degree one of a proper
curve, some `a` and `b` have no pole outside `P₀` and poles of orders `e` and `e + 1` at `P₀`. -/
theorem exists_consecutive_poleOrders (P₀ : CurvePlace X) (hP₀ : curveDeg k p P₀ = 1)
    (hcl : IsClosed ({P₀.val} : Set X)) :
    ∃ (e : ℕ) (a b : X.functionField),
      a ∈ poleSpace (curveVal hdvr) P₀ e ∧ a ≠ 0 ∧ ordZ (curveVal hdvr P₀) a = -e ∧
      b ∈ poleSpace (curveVal hdvr) P₀ (e + 1) ∧ b ≠ 0 ∧
        ordZ (curveVal hdvr P₀) b = -(e + 1) := by
  classical
  have := hdvr P₀.val P₀.property
  set U : X.Opens := ⟨({P₀.val} : Set X)ᶜ, hcl.isOpen_compl⟩ with hUdef
  have hU : IsAffineOpen U := affineComplementOfClosedPoint k p inferInstance
    inferInstance hcl
  have hηU : genericPoint X ∈ U := by
    change genericPoint X ∉ ({P₀.val} : Set X)
    intro h
    have h' : genericPoint X = P₀.val := h
    have key : ∀ y : X, y = P₀.val → IsField (X.presheaf.stalk y) → False := by
      intro y hy hf
      subst hy
      exact IsDiscreteValuationRing.not_isField _ hf
    exact key _ h' (Field.toIsField X.functionField)
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk P₀.val)
  set π' := algebraMap (X.presheaf.stalk P₀.val) X.functionField π with hπ'
  have hπ'0 : π' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hπ.ne_zero
  have hπord : X.ord π' P₀.val = 1 := Scheme.ord_algebraMap_irreducible hπ
  obtain ⟨a', b', hb', hab⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) π'
  have hb'0 : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  set a := algebraMap Γ(X, U) X.functionField a' with ha
  set b := algebraMap Γ(X, U) X.functionField b' with hb
  have hb0 : b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb'0
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab
    exact hπ'0 hab.symm
  -- no poles outside `P₀`
  have hreg : ∀ (c : Γ(X, U)) (x : X), x ≠ P₀.val →
      0 ≤ X.ord (algebraMap Γ(X, U) X.functionField c) x := by
    intro c x hx
    exact zero_le_ord_germToFunctionField (U := U) (show x ∈ U from hx) c
  have hD := hasDegreeFormula_curveVal hdvr k p
  have hle0 : ∀ c : Γ(X, U), algebraMap Γ(X, U) X.functionField c ≠ 0 →
      X.ord (algebraMap Γ(X, U) X.functionField c) P₀.val ≤ 0 := by
    intro c hc
    have h := sum_ordZ_le_zero hD hc {P₀} fun P hP => by
      rw [ordZ_curveVal]
      exact hreg c P.val fun h => hP (by simp [Subtype.ext h])
    simpa [ordZ_curveVal, hP₀] using h
  -- the orders at `P₀`
  have hrel : X.ord a P₀.val = 1 + X.ord b P₀.val := by
    have : a = π' * b := by rw [← hab]; field_simp
    rw [this, Scheme.ord_mul hπ'0 hb0, hπord]
  have hbneg : X.ord b P₀.val ≤ 0 := hle0 b' hb0
  have hane : X.ord a P₀.val ≤ 0 := hle0 a' ha0
  obtain ⟨β, hβ⟩ : ∃ β : ℕ, X.ord b P₀.val = -((β : ℤ) + 1) :=
    ⟨(-(X.ord b P₀.val) - 1).toNat, by omega⟩
  have hmem : ∀ (c : Γ(X, U)) (n : ℕ), algebraMap Γ(X, U) X.functionField c ≠ 0 →
      -(n : ℤ) ≤ X.ord (algebraMap Γ(X, U) X.functionField c) P₀.val →
      algebraMap Γ(X, U) X.functionField c ∈ poleSpace (curveVal hdvr) P₀ n := by
    intro c n hc hn
    refine ⟨?_, fun P hP => ?_⟩
    · rw [← le_ordZ_iff hc, ordZ_curveVal]
      exact hn
    · have := (le_ordZ_iff (w := curveVal hdvr P) hc 0).1 (by
        rw [ordZ_curveVal hdvr]; exact hreg c P.val fun h => hP (Subtype.ext h))
      simpa using this
  refine ⟨β, a, b, hmem a' β ha0 (by rw [← ha]; omega), ha0, ?_,
    hmem b' (β + 1) hb0 (by rw [← hb]; push_cast; omega),
    hb0, ?_⟩
  · rw [ordZ_curveVal]
    omega
  · rw [ordZ_curveVal, hβ]

end Stacks.BombieriStepanov

end
