module

public import Hilbert326.ResidueHom

/-! An integral order and an overorder have the same maps to the prime field
if the cokernel is killed by an integer prime to that characteristic. -/

public noncomputable section

namespace Hilbert326.Revised

/-- Restriction on prime-field residue maps is a bijection when an integer prime
to `p` kills the cokernel of an injective inclusion of rings. -/
def residueHomEquivOfIndex {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (hi : Function.Injective i) (p : ℕ) (hp : p.Prime)
    (z : ℤ) (hz : (z : ZMod p) ≠ 0)
    (hindex : ∀ b : B, ∃ a : A, i a = (z : B) * b) :
    (B →+* ZMod p) ≃ (A →+* ZMod p) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let a (b : B) := (hindex b).choose
  have ha (b : B) : i (a b) = (z : B) * b := (hindex b).choose_spec
  let c : ZMod p := z
  have hc : c ≠ 0 := hz
  refine Equiv.ofBijective (fun F : B →+* ZMod p => F.comp i) ⟨?_, ?_⟩
  · intro F G h
    apply RingHom.ext
    intro b
    have hval := RingHom.congr_fun h (a b)
    change F (i (a b)) = G (i (a b)) at hval
    rw [ha, map_mul, map_mul, map_intCast, map_intCast] at hval
    exact mul_left_cancel₀ hc hval
  · intro F
    have ha0 : a 0 = 0 := hi (by rw [ha, mul_zero, map_zero])
    have ha1 : a 1 = (z : A) := hi (by rw [ha, mul_one, map_intCast])
    have ha_add (b d : B) : a (b + d) = a b + a d := hi (by rw [ha, map_add, ha, ha, mul_add])
    have ha_mul (b d : B) : (z : A) * a (b * d) = a b * a d := hi (by
      rw [map_mul, map_mul, map_intCast, ha, ha, ha]
      ring)
    let G : B →+* ZMod p := {
      toFun := fun b => c⁻¹ * F (a b)
      map_zero' := by rw [ha0, map_zero, mul_zero]
      map_one' := by rw [ha1, map_intCast, inv_mul_cancel₀ hc]
      map_add' := fun b d => by rw [ha_add, map_add, mul_add]
      map_mul' := fun b d => by
        have hmul := congrArg F (ha_mul b d)
        rw [map_mul, map_mul, map_intCast] at hmul
        change c * F (a (b * d)) = F (a b) * F (a d) at hmul
        calc
          c⁻¹ * F (a (b * d)) = c⁻¹ * c⁻¹ * (c * F (a (b * d))) := by
            rw [mul_assoc, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul]
          _ = (c⁻¹ * F (a b)) * (c⁻¹ * F (a d)) := by rw [hmul]; ring }
    refine ⟨G, RingHom.ext fun x => ?_⟩
    have hax : a (i x) = (z : A) * x := hi (by rw [ha, map_mul, map_intCast])
    change c⁻¹ * F (a (i x)) = F x
    rw [hax, map_mul, map_intCast, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- The same actual restriction bijection works over any field where the
integer annihilator is nonzero, including algebraic residue extensions. -/
@[expose] def residueHomEquivOfDenominator {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (hi : Function.Injective i) (k : Type*) [Field k]
    (z : ℤ) (hz : (z : k) ≠ 0)
    (hindex : ∀ b : B, ∃ a : A, i a = (z : B) * b) :
    (B →+* k) ≃ (A →+* k) := by
  classical
  let a (b : B) := (hindex b).choose
  have ha (b : B) : i (a b) = (z : B) * b := (hindex b).choose_spec
  let c : k := z
  have hc : c ≠ 0 := hz
  refine Equiv.ofBijective (fun F : B →+* k => F.comp i) ⟨?_, ?_⟩
  · intro F G h
    apply RingHom.ext
    intro b
    have hval := RingHom.congr_fun h (a b)
    change F (i (a b)) = G (i (a b)) at hval
    rw [ha, map_mul, map_mul, map_intCast, map_intCast] at hval
    exact mul_left_cancel₀ hc hval
  · intro F
    have ha0 : a 0 = 0 := hi (by rw [ha, mul_zero, map_zero])
    have ha1 : a 1 = (z : A) := hi (by rw [ha, mul_one, map_intCast])
    have ha_add (b d : B) : a (b + d) = a b + a d := hi (by rw [ha, map_add, ha, ha, mul_add])
    have ha_mul (b d : B) : (z : A) * a (b * d) = a b * a d := hi (by
      rw [map_mul, map_mul, map_intCast, ha, ha, ha]
      ring)
    let G : B →+* k := {
      toFun := fun b => c⁻¹ * F (a b)
      map_zero' := by rw [ha0, map_zero, mul_zero]
      map_one' := by rw [ha1, map_intCast, inv_mul_cancel₀ hc]
      map_add' := fun b d => by rw [ha_add, map_add, mul_add]
      map_mul' := fun b d => by
        have hmul := congrArg F (ha_mul b d)
        rw [map_mul, map_mul, map_intCast] at hmul
        change c * F (a (b * d)) = F (a b) * F (a d) at hmul
        calc
          c⁻¹ * F (a (b * d)) = c⁻¹ * c⁻¹ * (c * F (a (b * d))) := by
            rw [mul_assoc, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc, one_mul]
          _ = (c⁻¹ * F (a b)) * (c⁻¹ * F (a d)) := by rw [hmul]; ring }
    refine ⟨G, RingHom.ext fun x => ?_⟩
    have hax : a (i x) = (z : A) * x := hi (by rw [ha, map_mul, map_intCast])
    change c⁻¹ * F (a (i x)) = F x
    rw [hax, map_mul, map_intCast, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

end Hilbert326.Revised
