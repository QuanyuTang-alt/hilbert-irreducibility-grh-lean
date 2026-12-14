module

public import Hilbert326.SincParseval
public import Hilbert326.ResidueAveraging

/-! Exact masses of the paper's sinc weight on the full integers and their residue fibers. -/

public noncomputable section

namespace Hilbert326.Revised

@[expose] def residueEquiv (q : ℕ) (hq : q ≠ 0) (a : ℤ) :
    ℤ ≃ {t : ℤ // (t : ZMod q) = (a : ZMod q)} :=
  Equiv.ofBijective (fun n => ⟨a + (q : ℤ) * n, by simp⟩) (by
    constructor
    · intro x y h
      have he : a + (q : ℤ) * x = a + (q : ℤ) * y := congrArg Subtype.val h
      have hz : (q : ℤ) * (x-y) = 0 := by linarith
      have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hq')
    · intro t
      have hz : ((t.val - a : ℤ) : ZMod q) = 0 := by rw [Int.cast_sub, t.property, sub_self]
      obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
      exact ⟨n, Subtype.ext (by change a + (q : ℤ) * n = t.val; linarith)⟩)

/-- The total integer mass of the squared sinc is exactly the window length. -/
theorem hasSum_sincWeight (T : ℝ) (hT : 1 ≤ T) : HasSum (sincWeight T) T := by
  have h₀ : 0 < T := by linarith
  have h := hasSum_sincShift (1/T) (T/2) (by positivity)
    ((div_le_iff₀ h₀).2 (by simpa using hT))
  convert h using 1
  · funext t
    unfold sincWeight
    congr 2
    ring
  · field_simp

/-- Every residue class has the same exact mass, provided the modulus is no
larger than the window length. The sum is over all integers, not just the window. -/
theorem hasSum_sincWeight_residue (T : ℝ) (q : ℕ) (hq : q ≠ 0) (hqT : (q : ℝ) ≤ T)
    (b : ZMod q) : HasSum (fun t : {t : ℤ // (t : ZMod q) = b} => sincWeight T t) (T/q) := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective b
  have hq₀ : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hT : 0 < T := hq₀.trans_le hqT
  let e := residueEquiv q hq a
  apply e.hasSum_iff.mp
  have h := hasSum_sincShift ((q : ℝ)/T) ((T/2-a)/q) (by positivity)
    ((div_le_iff₀ hT).2 (by simpa using hqT))
  convert h using 1
  · funext n
    change sincWeight T (a + (q : ℤ) * n) = _
    unfold sincWeight
    push_cast
    congr 2
    field_simp
    <;> ring
  · field_simp

open Hilbert326 Finset

/-- The exact root-sum identity for the unconditional squared-sinc weight. -/
theorem sincWeightedRootSum (P : Bivariate) (A : Finset ℕ) (hA : ∀ p ∈ A, p ≠ 0)
    (T : ℝ) (hT : 1 ≤ T) (hAT : ∀ p ∈ A, (p : ℝ) ≤ T) :
    (∑' t : ℤ, sincWeight T t * ∑ p : A.attach, (@fiberRoots P p.1.1 ⟨hA p.1.1 p.1.2⟩
      (t : ZMod p.1.1) : ℝ) * Real.log p.1.1) =
    T * ∑ p : A.attach, ((@planePoints P p.1.1 ⟨hA p.1.1 p.1.2⟩).card : ℝ) /
      p.1.1 * Real.log p.1.1 := by
  apply weightedRootSum P A hA (sincWeight T) (hasSum_sincWeight T hT).summable T
  intro p hp b
  exact (hasSum_sincWeight_residue T p (hA p hp) (hAT p hp) b).tsum_eq

end Hilbert326.Revised
