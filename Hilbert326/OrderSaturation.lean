module

public import Hilbert326.LatticeIndex

/-! Reducedness of the order modulo a rational prime makes the order saturated
at that prime in an integral overorder. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial

/-- If an integral multiple `p * b` lies in the order, then its preimage is zero
in the reduced quotient by `p`. This does not require the overorder to be a field. -/
theorem integral_mul_mem_primeSpan {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (hi : Function.Injective i) (p : ℕ)
    (hred : IsReduced (A ⧸ Ideal.span {(p : A)}))
    {a : A} {b : B} (hb : IsIntegral ℤ b) (hab : i a = (p : B) * b) :
    a ∈ Ideal.span {(p : A)} := by
  let J : Ideal A := Ideal.span {(p : A)}
  let q := Ideal.Quotient.mk J
  letI := hred
  rcases subsingleton_or_nontrivial (A ⧸ J) with h | h
  · exact Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim (q a) 0)
  haveI : Nontrivial (A ⧸ J) := h
  obtain ⟨Q, hm, he⟩ := hb
  change Q.eval₂ (algebraMap ℤ B) b = 0 at he
  have he' : Q.eval₂ (Int.castRingHom B) b = 0 := by
    rwa [show Int.castRingHom B = algebraMap ℤ B from Subsingleton.elim _ _]
  let R := Q.scaleRoots (p : ℤ)
  have hr : R.eval₂ (Int.castRingHom A) a = 0 := by
    apply hi
    rw [hom_eval₂, map_zero, hab]
    rw [show i.comp (Int.castRingHom A) = Int.castRingHom B from Subsingleton.elim _ _]
    have hh := scaleRoots_eval₂_eq_zero (Int.castRingHom B) (s := (p : ℤ)) he'
    rw [map_natCast] at hh
    exact hh
  have hcast : (↑(p : ℤ) : A ⧸ J) = 0 := by
    rw [Int.cast_natCast, ← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [J]))
  have hmap : R.map (Int.castRingHom (A ⧸ J)) = X ^ Q.natDegree := by
    have hh : (Int.castRingHom (A ⧸ J)) (p : ℤ) = 0 := hcast
    rw [map_scaleRoots _ _ _ (by simp [hm.leadingCoeff]), hh,
      scaleRoots_zero, Monic.leadingCoeff (hm.map _), one_smul, (hm.natDegree_map _)]
  have hz := congrArg q hr
  rw [hom_eval₂, map_zero, show q.comp (Int.castRingHom A) = Int.castRingHom (A ⧸ J) from
    Subsingleton.elim _ _, eval₂_eq_eval_map, hmap, eval_pow, eval_X] at hz
  letI := hred
  exact Ideal.Quotient.eq_zero_iff_mem.mp (IsNilpotent.eq_zero ⟨Q.natDegree, hz⟩)

/-- Strip all factors of `p` from an integer annihilator of the overorder quotient. -/
theorem exists_primeTo_annihilator {A B : Type*} [CommRing A] [CommRing B]
    (i : A →+* B) (hi : Function.Injective i) (p : ℕ) (hp : p.Prime)
    (hred : IsReduced (A ⧸ Ideal.span {(p : A)}))
    (hint : ∀ b : B, IsIntegral ℤ b) (hcancel : ∀ {b c : B}, (p : B) * b = (p : B) * c → b = c)
    (z : ℤ) (hz : z ≠ 0) (hindex : ∀ b : B, ∃ a : A, i a = (z : B) * b) :
    ∃ w : ℤ, (w : ZMod p) ≠ 0 ∧ ∀ b : B, ∃ a : A, i a = (w : B) * b := by
  classical
  let P (n : ℕ) := 0 < n ∧ ∃ w : ℤ, w.natAbs = n ∧ ∀ b : B, ∃ a : A, i a = (w : B) * b
  have hP : ∃ n, P n := ⟨z.natAbs, Int.natAbs_pos.mpr hz, z, rfl, hindex⟩
  obtain ⟨hn, w, hw, hwi⟩ := Nat.find_spec hP
  refine ⟨w, ?_, hwi⟩
  intro hzero
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd w p).mp hzero
  have hu0 : u ≠ 0 := by
    intro h
    rw [hu, h, mul_zero, Int.natAbs_zero] at hw
    omega
  have huindex (b : B) : ∃ a : A, i a = (u : B) * b := by
    obtain ⟨a, ha⟩ := hwi b
    have ha' : i a = (p : B) * ((u : B) * b) := by
      rw [ha, hu, Int.cast_mul, Int.cast_natCast, mul_assoc]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp
      (integral_mul_mem_primeSpan i hi p hred (hint _) ha')
    refine ⟨c, hcancel ?_⟩
    calc
      (p : B) * i c = i ((p : A) * c) := by rw [map_mul, map_natCast]
      _ = i a := congrArg i hc.symm
      _ = _ := ha'
  have huP : P u.natAbs := ⟨Int.natAbs_pos.mpr hu0, u, rfl, huindex⟩
  have hle := Nat.find_min' hP huP
  rw [hu, Int.natAbs_mul, Int.natAbs_natCast] at hw
  have hlt : u.natAbs < p * u.natAbs := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Int.natAbs_pos.mpr hu0)
  omega

end Hilbert326.Revised
