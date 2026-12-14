module

public import Hilbert326.Statement

/-! Exact finite-field root counts used when reversing the two sums.
In particular a zero reduced fiber contributes all elements of the field. -/

public noncomputable section

namespace Hilbert326

open Finset

/-- The number of roots in the fiber with first (X-)coordinate `x`. -/
@[expose] def fiberRoots (P : Bivariate) (p : ℕ) [NeZero p] (x : ZMod p) : ℕ := by
  classical
  exact (univ.filter fun y : ZMod p =>
    MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) ![y, x] P = 0).card

/-- Points of the reduction over the prime field, recorded as pairs (x,y). -/
def planePoints (P : Bivariate) (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) := by
  classical
  exact univ.filter fun z => MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) ![z.2, z.1] P = 0

/-- Summing over residue classes is exactly the point count of the plane curve. -/
theorem sum_fiberRoots (P : Bivariate) (p : ℕ) [NeZero p] :
    (∑ x : ZMod p, fiberRoots P p x) = (planePoints P p).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (t := univ) (f := Prod.fst) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun x _ => ?_
  unfold fiberRoots
  symm
  apply Finset.card_bij (fun z _ => z.2)
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [← hz.2]
    simpa [planePoints] using hz.1
  · rintro ⟨a,b⟩ hz ⟨c,d⟩ hw hh
    simp only [mem_filter] at hz hw
    exact Prod.ext (hz.2.trans hw.2.symm) hh
  · intro y hy
    refine ⟨(x,y), ?_, rfl⟩
    simp [planePoints] at hy ⊢
    exact hy

set_option maxHeartbeats 800000 in
/-- The coarse point-count bound used at excluded primes, provided that the
reduced polynomial is not the zero polynomial. -/
theorem planePoints_card_le (P : Bivariate) (p : ℕ) (hp : p.Prime)
    (hn : MvPolynomial.map (Int.castRingHom (ZMod p)) P ≠ 0) :
    (@planePoints P p (NeZero.mk hp.ne_zero)).card ≤ P.totalDegree * p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  let Q := MvPolynomial.map (Int.castRingHom (ZMod p)) P
  let s : Finset (ZMod p) := univ
  let A := (Fintype.piFinset fun _ : Fin 2 => s).filter fun f => MvPolynomial.eval f Q = 0
  have hA : (planePoints P p).card = A.card := by
    apply Finset.card_bij (fun z _ => ![z.2, z.1])
    · intro z hz
      exact mem_filter.2 ⟨Fintype.mem_piFinset.2 (fun _ => mem_univ _),
        by change MvPolynomial.eval ![z.2, z.1]
             (MvPolynomial.map (Int.castRingHom (ZMod p)) P) = 0
           rw [← MvPolynomial.eval₂_eq_eval_map]
           exact (Finset.mem_filter.1 (show z ∈ univ.filter (fun z : ZMod p × ZMod p =>
             MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) ![z.2, z.1] P = 0) from hz)).2⟩
    · intro a _ b _ hab
      exact Prod.ext (by simpa using congrFun hab (1 : Fin 2))
        (by simpa using congrFun hab (0 : Fin 2))
    · intro f hf
      have hv : (![f 0, f 1] : Fin 2 → ZMod p) = f := by
        funext i
        fin_cases i <;> simp
      refine ⟨(f 1, f 0), mem_filter.2 ⟨mem_univ _, ?_⟩, hv⟩
      rw [MvPolynomial.eval₂_eq_eval_map]
      exact hv.symm ▸ (Finset.mem_filter.1 hf).2
  have hdeg : Q.totalDegree ≤ P.totalDegree := by
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset (Int.castRingHom (ZMod p)) P)
  have hS : s.card = p := by simp [s, ZMod.card]
  have hq : (0 : ℚ≥0) < p := by exact_mod_cast hp.pos
  have h := MvPolynomial.schwartz_zippel_totalDegree (p := Q) hn s
  change (A.card : ℚ≥0) / (s.card ^ 2 : ℚ≥0) ≤ (Q.totalDegree : ℚ≥0) / s.card at h
  rw [hS] at h
  have h' : (A.card : ℚ≥0) ≤ (Q.totalDegree : ℚ≥0) * (p : ℚ≥0) := by
    have hh := (div_le_div_iff₀ (pow_pos hq 2) hq).1 h
    rw [pow_two, ← mul_assoc] at hh
    exact le_of_mul_le_mul_right hh hq
  rw [hA]
  exact (show A.card ≤ Q.totalDegree * p by exact_mod_cast h').trans
    (Nat.mul_le_mul_right p hdeg)

end Hilbert326
