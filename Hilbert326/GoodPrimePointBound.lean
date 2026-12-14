module

public import Hilbert326.ComponentNoether
public import Hilbert326.CurvePointBound

/-! Passage from the single-component Weil bound to the actual primitive
curve at each good prime. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 MvPolynomial

/-- The upper bound used for a Frobenius-fixed irreducible component. -/
@[expose] def AffinePlaneWeilUpper : Prop :=
  ∀ (p : ℕ) (hp : p.Prime),
    letI : Fact p.Prime := ⟨hp⟩
    let k := AlgebraicClosure (ZMod p)
    letI : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
    letI : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
    letI : ExpChar k p := .prime hp
    ∀ f : MvPolynomial (Fin 2) k,
      Irreducible f → MvPolynomial.map (frobenius k p) f = f → f.totalDegree < p →
      ((componentRationalPoints p f).card : ℝ) ≤
        p + 2 * Real.sqrt p * (f.totalDegree : ℝ)^2

/-- Outside the actual finite bad-prime set, sum the point bounds for the
fixed components and the Bézout bounds for the other components. -/
theorem primitiveCurve_good_prime_point_bound (weil : AffinePlaneWeilUpper)
    (P : Bivariate) (hY : 0 < yDegree P) (hi : Irreducible (genericFiber P))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) (primitiveFiber P))) :
    let K := componentCoefficientField (k := ℚ) g
    ∃ bad : Finset ℕ, (∀ p ∈ bad, p.Prime) ∧
      (∑ p ∈ bad, Real.log (p : ℝ)) ≤ 64*(P.totalDegree : ℝ)^2*complexity P ∧
      ∀ (p : ℕ) (hp : p.Prime), p ∉ bad →
        ((@planePoints (primitiveFiber P) p ⟨hp.ne_zero⟩).card : ℝ) ≤
          (degreeOneCount K p : ℝ) * p + 2 * Real.sqrt p * (P.totalDegree : ℝ)^2 := by
  classical
  intro K
  let F := primitiveFiber P
  let a := MonomialOrder.lex.leadingCoeff F
  obtain ⟨bad, hb, hbudget, hgood⟩ := primitiveCurve_good_components P hY hi g hg
  refine ⟨bad, hb, hbudget, ?_⟩
  intro p hp hpbad
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let k := AlgebraicClosure (ZMod p)
  letI : Algebra (ZMod p) k := (ZMod.castHom dvd_rfl k).toAlgebra
  letI : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  letI : ExpChar k p := .prime hp
  obtain ⟨hple, hparts⟩ := hgood p hp hpbad
  obtain ⟨ha, S, hS, hprod, hfixed⟩ := hparts k
  have hP : asY P ≠ 0 := by
    intro hz
    exact hi.ne_zero (by simp [genericFiber, hz])
  have hFdeg : F.totalDegree ≤ P.totalDegree := primitiveFiber_totalDegree_le P hP
  have hgdeg : g.totalDegree ≤ P.totalDegree :=
    (Nat.le_mul_of_pos_left _ (Module.finrank_pos : 0 < Module.finrank ℚ K)).trans
      (primitive_component_degree_product_le P hY hi g hg)
  have hYdeg := (original_degree_complexity P hY).1
  have hD : P.totalDegree ≤ P.totalDegree ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hYdeg
  have hW (f : MvPolynomial (Fin 2) k) (hf : f ∈ S)
      (hfix : MvPolynomial.map (frobenius k p) f = f) :
      ((componentRationalPoints p f).card : ℝ) ≤ p + 2 * Real.sqrt p * (f.totalDegree : ℝ)^2 :=
    weil p hp f (hS f hf).1 hfix
      (by rw [(hS f hf).2.2]; exact (hgdeg.trans hD).trans_lt hple)
  have H := planePoints_le_of_components F p hp (K := k) (a : k) ha S
    (fun f hf => ⟨(hS f hf).1, (hS f hf).2.1⟩) hprod hW
  rw [hfixed] at H
  refine H.trans ?_
  gcongr

end Hilbert326.Revised
