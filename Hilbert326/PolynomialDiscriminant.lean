module

public import Hilbert326.FiberVandermonde

/-! A norm version of the polynomial discriminant formula. It avoids keeping a
sign convention in the subsequent absolute-discriminant estimate. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial Matrix Finset

/-- Evaluate the derivative of a split polynomial at any root, with the
leading coefficient retained even for a nonmonic polynomial. -/
theorem eval_derivative_split_root {g : ℂ[X]} (hg : g.Splits) {r : ℂ} (hr : r ∈ g.roots) :
    g.derivative.eval r = g.leadingCoeff * ((g.roots.erase r).map (r - ·)).prod := by
  classical
  conv_lhs => rw [hg.eq_prod_roots]
  rw [derivative_C_mul, eval_mul, eval_C, eval_multiset_prod_X_sub_C_derivative hr]

/-- The norm of the discriminant is the norm of the square of the root
Vandermonde, multiplied by the exact leading coefficient factor. -/
theorem polynomial_discr_norm_vandermonde (g : ℂ[X]) {n : ℕ} (hn : 0 < n)
    (hd : g.natDegree = n) (v : Fin n ↪ ℂ)
    (hr : (Finset.univ : Finset (Fin n)).val.map v = g.roots) :
    ‖g.discr‖ = ‖g.leadingCoeff‖ ^ (2 * (n - 1)) * ‖(Matrix.vandermonde v).det‖ ^ 2 := by
  classical
  let b := g.leadingCoeff
  have hb : b ≠ 0 := leadingCoeff_ne_zero.mpr (by intro h; simp [h] at hd; omega)
  have hrs (i : Fin n) : v i ∈ g.roots := by rw [← hr]; exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
  have hder (i : Fin n) : g.derivative.eval (v i) =
      b * ∏ j ∈ ({i}ᶜ : Finset (Fin n)), (v i - v j) := by
    rw [eval_derivative_split_root (IsAlgClosed.splits _) (hrs i), ← hr, ← Multiset.map_erase v v.injective,
      Multiset.map_map]
    congr 1
    have he : (Finset.univ : Finset (Fin n)).erase i = {i}ᶜ := by ext j; simp
    rw [← he]
    rfl
  have hres := resultant_eq_prod_eval g g.derivative (n-1)
    (by rw [← hd]; exact natDegree_derivative_le _) (IsAlgClosed.splits g)
  have hpos : 0 < g.degree := natDegree_pos_iff_degree_pos.mp (hd.symm ▸ hn)
  rw [← hd, resultant_deriv hpos, hd] at hres
  rw [← hr, Multiset.map_map] at hres
  change (-1 : ℂ) ^ (n * (n - 1) / 2) * b * g.discr =
    b ^ (n - 1) * ∏ i : Fin n, g.derivative.eval (v i) at hres
  simp_rw [hder, Finset.prod_mul_distrib] at hres
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hres
  have hnorm := congrArg norm hres
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod] at hnorm
  have hp : (∏ i : Fin n, ∏ j ∈ ({i}ᶜ : Finset (Fin n)), ‖v i - v j‖) =
      ‖(Matrix.vandermonde v).det‖ ^ 2 := by
    rw [← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun j i => ‖v i - v j‖)]
    rw [Matrix.det_vandermonde, norm_prod, pow_two, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [norm_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [norm_sub_rev (v i) (v j)]
  rw [hp] at hnorm
  have hpow : (n - 1) + n = 1 + 2 * (n - 1) := by omega
  rw [← mul_assoc, ← pow_add, hpow, pow_add, pow_one, mul_assoc] at hnorm
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hb) hnorm

/-- Polynomial discriminants commute with an injective coefficient map in
positive degree, by comparing the degree-indexed resultants. -/
theorem polynomial_discr_map_injective {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (φ : R →+* S) (hφ : Function.Injective φ) (f : R[X]) (hn : 0 < f.natDegree) :
    (f.map φ).discr = φ f.discr := by
  let g := f.map φ
  have hd : g.natDegree = f.natDegree := natDegree_map_eq_of_injective hφ f
  have hg : 0 < g.degree := natDegree_pos_iff_degree_pos.mp (hd.symm ▸ hn)
  have h := resultant_map_map f f.derivative f.natDegree (f.natDegree - 1) φ
  rw [← derivative_map] at h
  change g.resultant g.derivative f.natDegree (f.natDegree - 1) = _ at h
  rw [← hd, resultant_deriv hg, hd, resultant_deriv (natDegree_pos_iff_degree_pos.mp hn),
    map_mul, map_mul, map_pow, map_neg, map_one, leadingCoeff_map_of_injective hφ] at h
  have hnon : (-1 : S) ^ (f.natDegree * (f.natDegree-1) / 2) * φ f.leadingCoeff ≠ 0 :=
    mul_ne_zero (by simp) (fun h0 => (leadingCoeff_ne_zero.mpr
      (by intro hf; simp [hf] at hn)) (hφ (h0.trans (map_zero φ).symm)))
  exact mul_left_cancel₀ hnon h

/-- The triangular trace discriminant and polynomial discriminant have the
same absolute value, with no factor involving the leading coefficient lost. -/
theorem rationalBinaryBasis_abs_discr_eq (f : ℤ[X]) (hf : f ≠ 0) (hn : 0 < f.natDegree)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) :
    |(Algebra.discr ℚ (rationalBinaryBasis f hf hn) : ℝ)| = |(f.discr : ℝ)| := by
  classical
  let g := f.map (Int.castRingHom ℂ)
  have hd : g.natDegree = f.natDegree := natDegree_map_eq_of_injective Int.cast_injective f
  have hmaps : (f.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = g := by
    rw [Polynomial.map_map]
    exact congrArg (fun φ : ℤ →+* ℂ => f.map φ) (Subsingleton.elim _ _)
  have hg : g.Separable := hmaps ▸ hs.map
  let s : Finset ℂ := ⟨g.roots, Polynomial.nodup_roots hg⟩
  have hc : Fintype.card (Fin f.natDegree) = Fintype.card s := by
    rw [Fintype.card_fin, Fintype.card_coe, ← hd, (IsAlgClosed.splits g).natDegree_eq_card_roots]
    rfl
  let e : Fin f.natDegree ≃ s := Fintype.equivOfCardEq hc
  let v : Fin f.natDegree ↪ ℂ := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hv : (Finset.univ : Finset (Fin f.natDegree)).val.map v = g.roots := by
    have he : Finset.univ.map v = s := by
      change Finset.univ.map (e.toEmbedding.trans (Function.Embedding.subtype _)) = s
      rw [← Finset.map_map, Finset.map_univ_equiv]
      ext x
      simp
    exact congrArg Finset.val he
  have hr (i : Fin f.natDegree) :
      (f.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ ℂ) (v i) = 0 := by
    rw [eval₂_eq_eval_map, hmaps]
    apply (mem_roots (hg.ne_zero)).mp
    exact (e i).property
  have hV := rationalPowerBasis_discr_vandermonde f hf v v.injective hr
  have hP := polynomial_discr_norm_vandermonde g hn hd v hv
  have hL : g.leadingCoeff = (f.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective Int.cast_injective f
  have hD : g.discr = (f.discr : ℂ) :=
    polynomial_discr_map_injective (Int.castRingHom ℂ) Int.cast_injective f hn
  have hB := congrArg (fun q : ℚ => ‖(q : ℂ)‖) (rationalBinaryBasis_discr f hf hn)
  change ‖(Algebra.discr ℚ (rationalBinaryBasis f hf hn) : ℂ)‖ = _ at hB
  push_cast at hB
  rw [show (algebraMap ℚ ℂ : ℚ →+* ℂ) = Rat.castHom ℂ from Subsingleton.elim _ _] at hV
  change (Algebra.discr ℚ (rationalPowerBasis f hf) : ℂ) = _ at hV
  rw [hV, norm_mul, norm_pow, norm_pow, norm_pow, ← pow_mul,
    mul_comm (f.natDegree-1) 2, ← hL, ← hP, hD] at hB
  simpa only [Complex.norm_ratCast, Complex.norm_intCast] using hB

end Hilbert326.Revised
