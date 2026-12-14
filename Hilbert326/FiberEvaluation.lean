module

public import Hilbert326.IntegralSpecialization
public import Hilbert326.Roots

/-! Compatibility of the actual integral fibers with the plane-curve root count. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial

/-- Evaluating the integral specialization is the same as simultaneous evaluation. -/
theorem specializeInt_eval₂ {K : Type*} [CommRing K] (φ : ℤ →+* K)
    (P : Hilbert326.Bivariate) (t : ℤ) (y : K) :
    (specializeInt P t).eval₂ φ y = MvPolynomial.eval₂ φ ![y, φ t] P := by
  let G := MvPolynomial.finSuccEquiv ℤ 1 P
  let e := (MvPolynomial.uniqueAlgEquiv ℤ (Fin 1)).toRingHom
  let ψ : MvPolynomial (Fin 1) ℤ →+* K := MvPolynomial.eval₂Hom φ (fun _ => φ t)
  change ((G.map e).map (evalRingHom t)).eval₂ φ y = _
  rw [eval₂_map, eval₂_map]
  have he : (φ.comp (evalRingHom t)).comp e = ψ := by
    apply RingHom.ext
    intro H
    change φ ((e H).eval t) = H.eval₂ φ (fun _ => φ t)
    rw [← eval₂_at_apply]
    exact MvPolynomial.eval₂_const_uniqueAlgEquiv
  rw [he]
  let E := eval₂RingHom ψ y
  change E G = _
  dsimp only [G]
  rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.map_eval₂Hom]
  have hC : E.comp (C.comp (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 1) ℤ)) = φ :=
    Subsingleton.elim _ _
  rw [hC]
  have hargs : (fun i : Fin 2 => E (Fin.cases X (fun k => C (MvPolynomial.X k)) i)) =
      ![y, φ t] := by
    funext i
    fin_cases i
    · change E X = y
      exact eval₂_X _ _
    · change E (C (MvPolynomial.X (0 : Fin 1))) = φ t
      change (C (MvPolynomial.X (0 : Fin 1))).eval₂ ψ y = φ t
      rw [eval₂_C]
      exact MvPolynomial.eval₂Hom_X' _ _ _
  rw [hargs]
  rfl

/-- The pointwise root count used for plane-curve averaging counts exactly the
roots of the independently defined integral specialization modulo `p`. -/
theorem fiberRoots_eq_specializeInt (P : Hilbert326.Bivariate) (p : ℕ) [NeZero p] (t : ℤ) :
    Hilbert326.fiberRoots P p (t : ZMod p) =
      Nat.card {y : ZMod p // (specializeInt P t).eval₂ (Int.castRingHom (ZMod p)) y = 0} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa [Hilbert326.fiberRoots, specializeInt_eval₂]

end Hilbert326.Revised
