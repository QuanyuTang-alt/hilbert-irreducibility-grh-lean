module

public import Hilbert326.DiscriminantSize

/-! Preservation of degree and squarefreeness at primes outside the binary-form
bad integer. This does not yet count the prime ideals above those primes. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial

/-- A prime not dividing the leading coefficient times the discriminant is a
prime of degree-preserving separable reduction. In particular the statement does
not assume the derivative retains its degree modulo p. -/
theorem separable_mod_prime_of_not_dvd (f : ℤ[X]) (hn : 0 < f.natDegree)
    (p : ℕ) (hp : p.Prime) (hbad : ¬ (p : ℤ) ∣ f.leadingCoeff * f.discr) :
    let g := f.map (Int.castRingHom (ZMod p))
    g.natDegree = f.natDegree ∧ g.Separable := by
  letI : Fact p.Prime := ⟨hp⟩
  let φ := Int.castRingHom (ZMod p)
  let g := f.map φ
  change g.natDegree = f.natDegree ∧ g.Separable
  have hz : φ (f.leadingCoeff * f.discr) ≠ 0 := fun h =>
    hbad ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hlc : φ f.leadingCoeff ≠ 0 := by
    intro h
    exact hz (by rw [map_mul, h, zero_mul])
  have hd : g.natDegree = f.natDegree := by
    apply le_antisymm natDegree_map_le
    apply le_natDegree_of_ne_zero
    rw [coeff_map, coeff_natDegree]
    exact hlc
  refine ⟨hd, ?_⟩
  have hres : φ (f.resultant f.derivative f.natDegree (f.natDegree - 1)) ≠ 0 := by
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hn), mul_assoc, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) hz
  have he : g.resultant g.derivative f.natDegree (f.natDegree - 1) =
        φ (f.resultant f.derivative f.natDegree (f.natDegree - 1)) := by
    have h := Polynomial.resultant_map_map f f.derivative f.natDegree (f.natDegree - 1) φ
    rw [← derivative_map] at h
    exact h
  have hgD : g.derivative.natDegree ≤ f.natDegree - 1 := by
    rw [← hd]
    exact natDegree_derivative_le g
  obtain ⟨a, b, _, _, hab⟩ := exists_mul_add_mul_eq_C_resultant g g.derivative
    hd.le hgD (Or.inl hn.ne')
  let r := g.resultant g.derivative f.natDegree (f.natDegree - 1)
  have hr : r ≠ 0 := by
    dsimp only [r]
    rw [he]
    exact hres
  change IsCoprime g g.derivative
  refine ⟨C r⁻¹ * a, C r⁻¹ * b, ?_⟩
  calc
    _ = C r⁻¹ * (g * a + g.derivative * b) := by ring
    _ = 1 := by rw [hab, ← C_mul, inv_mul_cancel₀ hr, map_one]

/-- A positive-degree separable rational fiber has a nonzero bad-prime integer. -/
theorem leadingCoeff_mul_discr_ne_zero (f : ℤ[X]) (hn : 0 < f.natDegree)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) : f.leadingCoeff * f.discr ≠ 0 := by
  let φ := Int.castRingHom ℚ
  let g := f.map φ
  have hd : g.natDegree = f.natDegree := natDegree_map_eq_of_injective Int.cast_injective f
  have hd' : g.derivative.natDegree = f.natDegree - 1 := by rw [natDegree_derivative, hd]
  have h := Polynomial.resultant_map_map f f.derivative f.natDegree (f.natDegree - 1) φ
  rw [← derivative_map] at h
  change g.resultant g.derivative f.natDegree (f.natDegree - 1) = _ at h
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hn)] at h
  intro hz
  rw [mul_assoc, hz, mul_zero, map_zero] at h
  exact Polynomial.resultant_ne_zero g g.derivative hs (by rwa [hd, hd'])

end Hilbert326.Revised
