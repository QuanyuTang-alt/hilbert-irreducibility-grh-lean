module

public import Hilbert326.PrimitiveFiber
public import Hilbert326.Roots

/-! The actual primitive curve never reduces to the zero polynomial. -/

public noncomputable section

namespace Hilbert326.Revised

open Hilbert326 Polynomial

/-- Removing content over ℤ[X] also removes all constant prime divisors. -/
theorem primitiveFiber_map_ne_zero (P : Bivariate) (hP : asY P ≠ 0)
    (p : ℕ) (hp : p.Prime) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) (primitiveFiber P) ≠ 0 := by
  let F := primitiveFiber P
  have hprim : (asY F).IsPrimitive := by
    rw [asY_primitiveFiber]
    exact (asY P).isPrimitive_primPart
  intro hzero
  have hd (s : Fin 2 →₀ ℕ) : (p : ℤ) ∣ F.coeff s := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have he := congrArg (fun Q : MvPolynomial (Fin 2) (ZMod p) => Q.coeff s) hzero
    rw [MvPolynomial.coeff_map] at he
    simpa [F] using he
  have hC : C (C (p : ℤ)) ∣ asY F := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    rw [coefficient_pair]
    exact hd _
  have hu := isUnit_C.mp ((isPrimitive_iff_isUnit_of_C_dvd.mp hprim) _ hC)
  exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)

/-- The coarse upper bound at exceptional primes holds for the actual primitive
curve, with no extra nonzero-reduction hypothesis. -/
theorem primitiveFiber_planePoints_card_le (P : Bivariate) (hP : asY P ≠ 0)
    (p : ℕ) (hp : p.Prime) :
    (@planePoints (primitiveFiber P) p ⟨hp.ne_zero⟩).card ≤ P.totalDegree * p :=
  (planePoints_card_le _ p hp (primitiveFiber_map_ne_zero P hP p hp)).trans
    (Nat.mul_le_mul_right _ (primitiveFiber_totalDegree_le P hP))

end Hilbert326.Revised
