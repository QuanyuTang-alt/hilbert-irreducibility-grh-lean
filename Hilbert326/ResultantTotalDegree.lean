module

public import Hilbert326.AbsoluteFactorHeight
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! The total-degree budget of the actual Sylvester resultant.
Unlike a uniform entry bound, this retains the row-index cancellation. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open Polynomial Finset

/-- The sum of all row indices equals the two column-shift sums plus mn. -/
theorem sylvester_index_sum (m n : ℕ) :
    (∑ j : Fin (m+n), j.val) =
      (∑ j : Fin m, j.val) + (∑ j : Fin n, j.val) + m*n := by
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp [Nat.mul_comm, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Actual nonzero coefficients of a nested polynomial have their
outer index plus inner degree bounded by its multivariate total degree. -/
theorem nested_resultant_totalDegree_le {R : Type*} [CommRing R] [IsDomain R]
    (F G : MvPolynomial (Fin 2) R) (d e : ℕ)
    (hF : F.totalDegree ≤ d) (hG : G.totalDegree ≤ e) :
    let f := nestedEquiv R F
    let g := nestedEquiv R G
    (f.resultant g).natDegree ≤ f.natDegree*e + g.natDegree*d - f.natDegree*g.natDegree := by
  classical
  let f := nestedEquiv R F
  let g := nestedEquiv R G
  let m := f.natDegree
  let n := g.natDegree
  let A := f.sylvester g m n
  change A.det.natDegree ≤ m*e+n*d-m*n
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro τ _
  by_cases hz : (∏ j : Fin (m+n), A (τ j) j) = 0
  · simp [hz]
  have hentry (j : Fin (m+n)) : A (τ j) j ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hz) j (Finset.mem_univ j)
  let shift (j : Fin (m+n)) : ℕ := j.addCases (fun u => u.val) (fun u => u.val)
  let bound (j : Fin (m+n)) : ℕ := j.addCases (fun _ => e) (fun _ => d)
  have hdeg (j : Fin (m+n)) :
      (A (τ j) j).natDegree + (τ j).val ≤ bound j + shift j := by
    induction j using Fin.addCases with
    | left j =>
      have he' := hentry (Fin.castAdd n j)
      simp only [A, sylvester, Matrix.of_apply, Fin.addCases_left] at he' ⊢
      by_cases hi : (τ (Fin.castAdd n j)).val ∈ Set.Icc j.val (j.val+n)
      · simp only [if_pos hi] at he' ⊢
        obtain ⟨hlo, hhi⟩ := hi
        have hrow := (nested_row_degree_le G ((τ (Fin.castAdd n j)).val-j.val) he').trans hG
        dsimp only [g] at *
        simp only [shift, bound, Fin.addCases_left]
        omega
      · exact (he' (if_neg hi)).elim
    | right j =>
      have he' := hentry (Fin.natAdd m j)
      simp only [A, sylvester, Matrix.of_apply, Fin.addCases_right] at he' ⊢
      by_cases hi : (τ (Fin.natAdd m j)).val ∈ Set.Icc j.val (j.val+m)
      · simp only [if_pos hi] at he' ⊢
        obtain ⟨hlo, hhi⟩ := hi
        have hrow := (nested_row_degree_le F ((τ (Fin.natAdd m j)).val-j.val) he').trans hF
        dsimp only [f] at *
        simp only [shift, bound, Fin.addCases_right]
        omega
      · exact (he' (if_neg hi)).elim
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin (m+n)))) => hdeg j)
  simp only [Finset.sum_add_distrib] at hsum
  have hrows : (∑ j : Fin (m+n), (τ j).val) = ∑ j : Fin (m+n), j.val :=
    Equiv.sum_comp τ _
  have hshift : (∑ j : Fin (m+n), shift j) =
      (∑ j : Fin m, j.val)+(∑ j : Fin n, j.val) := by
    rw [Fin.sum_univ_add]
    simp only [shift, Fin.addCases_left, Fin.addCases_right]
  have hbound : (∑ j : Fin (m+n), bound j) = m*e+n*d := by
    rw [Fin.sum_univ_add]
    simp [bound, Nat.mul_comm]
  rw [hrows, sylvester_index_sum, hshift, hbound] at hsum
  have hp : (∏ j : Fin (m+n), A (τ j) j).natDegree ≤ m*e+n*d-m*n :=
    (Polynomial.natDegree_prod_le _ _).trans (by omega)
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ
  · rw [hτ, one_smul]
    exact hp
  · rw [hτ, Units.neg_smul, one_smul, Polynomial.natDegree_neg]
    exact hp

/-- The actual bivariate resultant has degree at most the product of
actual total degrees, not a cubic overestimate. -/
theorem nested_resultant_degree_le_product {R : Type*} [CommRing R] [IsDomain R]
    (F G : MvPolynomial (Fin 2) R) :
    ((nestedEquiv R F).resultant (nestedEquiv R G)).natDegree ≤ F.totalDegree*G.totalDegree := by
  have H := nested_resultant_totalDegree_le F G F.totalDegree G.totalDegree le_rfl le_rfl
  have hm := nested_outer_degree_le F
  have hn := nested_outer_degree_le G
  have hnon : (nestedEquiv R F).natDegree * G.totalDegree +
      (nestedEquiv R G).natDegree * F.totalDegree -
      (nestedEquiv R F).natDegree * (nestedEquiv R G).natDegree ≤ F.totalDegree*G.totalDegree := by
    have h1 : (nestedEquiv R F).natDegree * (nestedEquiv R G).natDegree ≤
        (nestedEquiv R F).natDegree * G.totalDegree := Nat.mul_le_mul_left _ hn
    have h2 : (F.totalDegree - (nestedEquiv R F).natDegree) *
        (G.totalDegree - (nestedEquiv R G).natDegree) ≥ 0 := Nat.zero_le _
    have hm' : F.totalDegree = (F.totalDegree - (nestedEquiv R F).natDegree) + (nestedEquiv R F).natDegree := by omega
    have hn' : G.totalDegree = (G.totalDegree - (nestedEquiv R G).natDegree) + (nestedEquiv R G).natDegree := by omega
    have hsub : (nestedEquiv R F).natDegree * G.totalDegree +
        (nestedEquiv R G).natDegree * F.totalDegree -
        (nestedEquiv R F).natDegree * (nestedEquiv R G).natDegree +
        (nestedEquiv R F).natDegree * (nestedEquiv R G).natDegree =
        (nestedEquiv R F).natDegree * G.totalDegree +
        (nestedEquiv R G).natDegree * F.totalDegree := Nat.sub_add_cancel (by omega)
    nlinarith
  exact H.trans hnon

/-- Nested polynomial evaluation is exactly bivariate evaluation, with
coordinate zero the outer variable and coordinate one the inner variable. -/
theorem nested_eval_eq {R : Type*} [CommRing R]
    (F : MvPolynomial (Fin 2) R) (x y : R) :
    ((nestedEquiv R F).map (Polynomial.evalRingHom y)).eval x =
      MvPolynomial.eval ![x,y] F := by
  let f : MvPolynomial (Fin 2) R →+* R :=
    (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom (Polynomial.evalRingHom y)).comp
      (nestedEquiv R).toRingHom)
  let g : MvPolynomial (Fin 2) R →+* R := MvPolynomial.eval ![x,y]
  have he : f = g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [f, g, nestedEquiv, MvPolynomial.finSuccEquiv_apply]
    · intro i
      fin_cases i
      · simp [f, g, nestedEquiv, MvPolynomial.finSuccEquiv_apply]
      · change f (MvPolynomial.X (Fin.succ (0 : Fin 1))) =
          g (MvPolynomial.X (Fin.succ (0 : Fin 1)))
        change Polynomial.eval x
          (Polynomial.map (Polynomial.evalRingHom y)
            (Polynomial.map (MvPolynomial.uniqueAlgEquiv R (Fin 1)).toRingHom
              (MvPolynomial.finSuccEquiv R 1 (MvPolynomial.X (Fin.succ (0 : Fin 1)))))) =
          MvPolynomial.eval ![x,y] (MvPolynomial.X (Fin.succ (0 : Fin 1)))
        rw [MvPolynomial.finSuccEquiv_X_succ]
        simp [MvPolynomial.uniqueAlgEquiv]
  exact RingHom.congr_fun he F

/-- A common affine zero makes the actual outer-variable resultant vanish
at its actual inner coordinate, even if specialization drops either degree. -/
theorem common_zero_nested_resultant {k : Type*} [Field k]
    (F G : MvPolynomial (Fin 2) k) (x y : k)
    (hn : 0 < (nestedEquiv k F).natDegree + (nestedEquiv k G).natDegree)
    (hF : MvPolynomial.eval ![x,y] F = 0) (hG : MvPolynomial.eval ![x,y] G = 0) :
    ((nestedEquiv k F).resultant (nestedEquiv k G)).eval y = 0 := by
  let f := nestedEquiv k F
  let g := nestedEquiv k G
  obtain ⟨a, b, _, _, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl
    (by change (nestedEquiv k F).natDegree ≠ 0 ∨ (nestedEquiv k G).natDegree ≠ 0; omega)
  let φ : k[X][X] →+* k := (Polynomial.evalRingHom x).comp
    (Polynomial.mapRingHom (Polynomial.evalRingHom y))
  have H := congrArg φ hab
  have hf : φ f = 0 := by exact (nested_eval_eq F x y).trans hF
  have hg : φ g = 0 := by exact (nested_eval_eq G x y).trans hG
  rw [map_add, map_mul, map_mul, hf, hg, zero_mul, zero_mul, zero_add] at H
  have he : φ (Polynomial.C (f.resultant g)) = (f.resultant g).eval y := by
    simp [φ]
  exact he ▸ H.symm

/-- The Bézout product-degree bound for any finite actual intersection set
whose inner projection separates points. No generic-degree preservation at
specialization is assumed. -/
theorem common_zero_card_le_degree_product_of_projection {k : Type*} [Field k]
    (F G : MvPolynomial (Fin 2) k) (S : Finset (k × k))
    (hS : ∀ z ∈ S, MvPolynomial.eval ![z.1,z.2] F = 0 ∧
      MvPolynomial.eval ![z.1,z.2] G = 0)
    (hn : 0 < (nestedEquiv k F).natDegree + (nestedEquiv k G).natDegree)
    (hres : (nestedEquiv k F).resultant (nestedEquiv k G) ≠ 0)
    (hinj : Set.InjOn Prod.snd (S : Set (k × k))) :
    S.card ≤ F.totalDegree*G.totalDegree := by
  classical
  let A := S.image Prod.snd
  have hcard : A.card = S.card := Finset.card_image_iff.mpr hinj
  have hroots : A.val ⊆ ((nestedEquiv k F).resultant (nestedEquiv k G)).roots := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact (Polynomial.mem_roots hres).mpr
      (common_zero_nested_resultant F G z.1 z.2 hn (hS z hz).1 (hS z hz).2)
  rw [← hcard]
  exact (Polynomial.card_le_degree_of_subset_roots hroots).trans
    (nested_resultant_degree_le_product F G)

/-- Distinct irreducible nested polynomials of positive outer degree have
nonzero actual resultant. Primitivity and fraction-field coprimality are
proved here rather than assumed as extra geometric hypotheses. -/
theorem nested_resultant_ne_zero_of_irreducible {k : Type*} [Field k]
    (F G : MvPolynomial (Fin 2) k) (hF : Irreducible F) (hG : Irreducible G)
    (hn : 0 < (nestedEquiv k F).natDegree) (hm : 0 < (nestedEquiv k G).natDegree)
    (hassoc : ¬ Associated F G) :
    (nestedEquiv k F).resultant (nestedEquiv k G) ≠ 0 := by
  let f := nestedEquiv k F
  let g := nestedEquiv k G
  let K := FractionRing k[X]
  let φ : k[X] →+* K := algebraMap k[X] K
  have hf : Irreducible f := (MulEquiv.irreducible_iff (nestedEquiv k)).mpr hF
  have hg : Irreducible g := (MulEquiv.irreducible_iff (nestedEquiv k)).mpr hG
  have hfp : f.IsPrimitive := hf.isPrimitive hn.ne'
  have hgp : g.IsPrimitive := hg.isPrimitive hm.ne'
  have hfm : Irreducible (f.map φ) := hfp.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hgm : Irreducible (g.map φ) := hgp.irreducible_iff_irreducible_map_fraction_map.mp hg
  have hnot : ¬ f.map φ ∣ g.map φ := by
    intro h
    have hd : f ∣ g := hfp.dvd_of_fraction_map_dvd_fraction_map h
    have ha : Associated f g := hf.associated_of_dvd hg hd
    apply hassoc
    have H := ha.map (nestedEquiv k).symm.toMonoidHom
    change Associated ((nestedEquiv k).symm (nestedEquiv k F))
      ((nestedEquiv k).symm (nestedEquiv k G)) at H
    simpa only [RingEquiv.symm_apply_apply] using H
  have hcop : IsCoprime (f.map φ) (g.map φ) :=
    (hfm.isRelPrime_iff_not_dvd.mpr hnot).isCoprime
  have hd := Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective k[X] K) f
  have he := Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective k[X] K) g
  have H := Polynomial.resultant_map_map f g f.natDegree g.natDegree φ
  change (f.map φ).resultant (g.map φ) f.natDegree g.natDegree = φ (f.resultant g) at H
  have hnon : (f.map φ).resultant (g.map φ) f.natDegree g.natDegree ≠ 0 := by
    rw [← hd, ← he]
    exact Polynomial.resultant_ne_zero _ _ hcop
  intro hz
  change f.resultant g = 0 at hz
  exact hnon (H.trans (by rw [hz, map_zero]))

end Hilbert326.Revised
