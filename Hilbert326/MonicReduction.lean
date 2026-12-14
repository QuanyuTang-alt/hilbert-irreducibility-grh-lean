module

public import Hilbert326.MonicOrder
public import Mathlib.Data.ZMod.QuotientRing

/-! The order modulo p is the polynomial quotient over the prime field. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial

/-- Reduction of an integral polynomial presentation commutes with the quotient. -/
def integralQuotientModEquiv (f : ℤ[X]) (p : ℕ) :
    (AdjoinRoot f ⧸ Ideal.span {(p : AdjoinRoot f)}) ≃+*
      AdjoinRoot (f.map (Int.castRingHom (ZMod p))) := by
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have he : Ideal.span {(p : AdjoinRoot f)} = I.map (AdjoinRoot.of f) := by
    simp [I, Ideal.map_span]
  let e := Int.quotientSpanNatEquivZMod p
  have hm : (f.map (Ideal.Quotient.mk I)).map e.toRingHom =
      f.map (Int.castRingHom (ZMod p)) := by
    rw [Polynomial.map_map]
    exact congrArg (fun h : ℤ →+* ZMod p => f.map h) (Subsingleton.elim _ _)
  exact (Ideal.quotEquivOfEq he).trans ((AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I f).trans
    (AdjoinRoot.mapRingEquiv e _ _ (hm ▸ Associated.refl _)))

/-- Separable reduction gives the reducedness needed for saturation. -/
theorem integralQuotientMod_reduced (f : ℤ[X]) (p : ℕ) (hp : p.Prime)
    (hs : (f.map (Int.castRingHom (ZMod p))).Separable) :
    IsReduced (AdjoinRoot f ⧸ Ideal.span {(p : AdjoinRoot f)}) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : IsReduced (AdjoinRoot (f.map (Int.castRingHom (ZMod p)))) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp
      (isRadical_iff_span_singleton.mp hs.squarefree.isRadical)
  let e := integralQuotientModEquiv f p
  exact isReduced_of_injective e e.injective

end Hilbert326.Revised
