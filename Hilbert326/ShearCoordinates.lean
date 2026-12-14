module

public import Hilbert326.ResultantTotalDegree

/-! A genuine linear shear separates any finite affine set over an infinite
field and preserves the actual polynomial total degree. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Finset

/-- The shear x -> x - c y, leaving y unchanged. -/
def shearPolynomial {k : Type*} [CommRing k] (c : k) :
    MvPolynomial (Fin 2) k →+* MvPolynomial (Fin 2) k :=
  MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1,
    MvPolynomial.X 1]

/-- The actual polynomial shear has its actual inverse. -/
theorem shearPolynomial_inverse {k : Type*} [CommRing k] (c : k)
    (F : MvPolynomial (Fin 2) k) : shearPolynomial (-c) (shearPolynomial c F) = F := by
  have he : (shearPolynomial (-c)).comp (shearPolynomial c) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [shearPolynomial]
    · intro i
      fin_cases i <;> simp [shearPolynomial] <;> ring
  exact RingHom.congr_fun he F

/-- The actual linear substitution does not increase total degree. -/
theorem shearPolynomial_totalDegree_le {k : Type*} [CommRing k] (c : k)
    (F : MvPolynomial (Fin 2) k) : (shearPolynomial c F).totalDegree ≤ F.totalDegree := by
  classical
  rcases subsingleton_or_nontrivial k with h | h
  · letI := h
    simp [Subsingleton.elim F 0, Subsingleton.elim (shearPolynomial c F) 0]
  letI := h
  nth_rw 1 [MvPolynomial.as_sum F]
  rw [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro s hs
  have hm : MvPolynomial.monomial s (F.coeff s) =
      MvPolynomial.C (F.coeff s) * ∏ i : Fin 2, MvPolynomial.X i ^ s i := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    intro i
    simp
  rw [hm, map_mul, map_prod]
  have hvar (i : Fin 2) : (shearPolynomial c (MvPolynomial.X i)).totalDegree ≤ 1 := by
    fin_cases i
    · simp only [shearPolynomial, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
        Matrix.cons_val_zero]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    · simp [shearPolynomial]
  calc
    _ ≤ (shearPolynomial c (MvPolynomial.C (F.coeff s))).totalDegree +
        (∏ i : Fin 2, shearPolynomial c (MvPolynomial.X i ^ s i)).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ ∑ i : Fin 2, s i := by
      have hC : (shearPolynomial c (MvPolynomial.C (F.coeff s))).totalDegree = 0 := by
        simp [shearPolynomial]
      rw [hC, zero_add]
      apply (MvPolynomial.totalDegree_finsetProd _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [map_pow]
      exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s i) (hvar i))
    _ ≤ F.totalDegree := by
      simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hs

/-- Actual invertible linear shear preserves total degree exactly. -/
theorem shearPolynomial_totalDegree {k : Type*} [CommRing k] (c : k)
    (F : MvPolynomial (Fin 2) k) : (shearPolynomial c F).totalDegree = F.totalDegree := by
  apply le_antisymm (shearPolynomial_totalDegree_le c F)
  simpa only [shearPolynomial_inverse] using shearPolynomial_totalDegree_le (-c) (shearPolynomial c F)

/-- Evaluation after shear is the actual affine coordinate substitution. -/
theorem shearPolynomial_eval {k : Type*} [CommRing k] (c x y : k)
    (F : MvPolynomial (Fin 2) k) :
    MvPolynomial.eval ![x,y] (shearPolynomial c F) = MvPolynomial.eval ![x-c*y,y] F := by
  change MvPolynomial.eval ![x,y]
    (MvPolynomial.eval₂ MvPolynomial.C ![MvPolynomial.X 0 - MvPolynomial.C c * MvPolynomial.X 1,
      MvPolynomial.X 1] F) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a; simp
  · funext i; fin_cases i <;> simp

/-- Over an infinite field, a linear projection x+c y separates every
point in an actual finite affine set. -/
theorem exists_separating_shear {k : Type*} [Field k] [Infinite k]
    (S : Finset (k × k)) : ∃ c : k, Set.InjOn (fun z : k × k => z.1+c*z.2) (S : Set (k × k)) := by
  classical
  let B : Finset k := (S ×ˢ S).image (fun z => (z.2.1-z.1.1)/(z.1.2-z.2.2))
  obtain ⟨c, hc⟩ := B.exists_notMem
  refine ⟨c, ?_⟩
  intro z hz w hw he
  change z.1+c*z.2 = w.1+c*w.2 at he
  by_cases h2 : z.2 = w.2
  · exact Prod.ext (by rw [h2] at he; exact add_right_cancel he) h2
  · have hd : z.2-w.2 ≠ 0 := sub_ne_zero.mpr h2
    have he' : c*(z.2-w.2) = w.1-z.1 := by linear_combination he
    have hb : (w.1-z.1)/(z.2-w.2) = c := (div_eq_iff hd).mpr he'.symm
    exact (hc (hb ▸ Finset.mem_image.mpr ⟨(z,w), Finset.mem_product.mpr ⟨hz,hw⟩, rfl⟩)).elim

/-- The shear is a genuine ring equivalence, not only a substitution map. -/
def shearEquiv {k : Type*} [CommRing k] (c : k) :
    MvPolynomial (Fin 2) k ≃+* MvPolynomial (Fin 2) k where
  toFun := shearPolynomial c
  invFun := shearPolynomial (-c)
  left_inv := shearPolynomial_inverse c
  right_inv := by intro F; simpa using shearPolynomial_inverse (-c) F
  map_mul' := map_mul _
  map_add' := map_add _

/-- Swapping the two actual affine coordinates. -/
def swapEquiv (k : Type*) [CommRing k] :
    MvPolynomial (Fin 2) k ≃+* MvPolynomial (Fin 2) k :=
  (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1)).toRingEquiv

/-- Use the separating projection as the inner coordinate of the resultant. -/
def projectionEquiv {k : Type*} [CommRing k] (c : k) :
    MvPolynomial (Fin 2) k ≃+* MvPolynomial (Fin 2) k :=
  (shearEquiv c).trans (swapEquiv k)

theorem projectionEquiv_totalDegree {k : Type*} [CommRing k] (c : k)
    (F : MvPolynomial (Fin 2) k) : (projectionEquiv c F).totalDegree = F.totalDegree := by
  change (MvPolynomial.renameEquiv k (Equiv.swap (0 : Fin 2) 1) (shearPolynomial c F)).totalDegree = _
  rw [MvPolynomial.totalDegree_renameEquiv, shearPolynomial_totalDegree]

theorem projectionEquiv_eval {k : Type*} [CommRing k] (c x y : k)
    (F : MvPolynomial (Fin 2) k) :
    MvPolynomial.eval ![y,x+c*y] (projectionEquiv c F) = MvPolynomial.eval ![x,y] F := by
  change MvPolynomial.eval ![y,x+c*y]
    (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (shearPolynomial c F)) = _
  rw [MvPolynomial.eval_rename]
  have he : (![y,x+c*y] ∘ Equiv.swap (0 : Fin 2) 1) = (![x+c*y,y] : Fin 2 → k) := by
    funext i
    fin_cases i <;> simp
  rw [he, shearPolynomial_eval]
  simp

/-- The actual transformed finite set has equal cardinality and separated
inner coordinates; both are supplied by the chosen genuine projection. -/
theorem projection_points_card_and_inj {k : Type*} [Field k] [DecidableEq k] (c : k)
    (S : Finset (k × k))
    (hinj : Set.InjOn (fun z : k × k => z.1+c*z.2) (S : Set (k × k))) :
    let T := S.image (fun z => (z.2,z.1+c*z.2))
    T.card = S.card ∧ Set.InjOn Prod.snd (T : Set (k × k)) := by
  classical
  let f (z : k × k) := (z.2,z.1+c*z.2)
  have hf : Function.Injective f := by
    intro z w h
    have h2 := congrArg Prod.fst h
    have h1 := congrArg Prod.snd h
    change z.2 = w.2 at h2
    change z.1+c*z.2 = w.1+c*w.2 at h1
    exact Prod.ext (by rw [h2] at h1; exact add_right_cancel h1) h2
  refine ⟨Finset.card_image_iff.mpr hf.injOn, ?_⟩
  intro z hz w hw he
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  exact congrArg f (hinj hu hv he)

/-- If an irreducible curve has outer degree zero, then every finite
intersection with a distinct irreducible curve has at most the product
of their actual total degrees. This handles projection-degenerate lines. -/
theorem intersection_card_le_of_outer_degree_zero {k : Type*} [Field k] [IsAlgClosed k]
    (F G : MvPolynomial (Fin 2) k) (hF : Irreducible F) (hG : Irreducible G)
    (hassoc : ¬ Associated F G) (S : Finset (k × k))
    (hS : ∀ z ∈ S, MvPolynomial.eval ![z.1,z.2] F = 0 ∧ MvPolynomial.eval ![z.1,z.2] G = 0)
    (hn : (nestedEquiv k F).natDegree = 0) : S.card ≤ F.totalDegree*G.totalDegree := by
  classical
  by_cases hs : S.Nonempty
  swap
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
  obtain ⟨z, hz⟩ := hs
  let f := nestedEquiv k F
  have hf : Irreducible f := (MulEquiv.irreducible_iff (nestedEquiv k)).mpr hF
  have he : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn
  let q := f.coeff 0
  have hq : Irreducible q := by
    refine ⟨?_, ?_⟩
    · intro hu
      exact hf.not_isUnit (he ▸ hu.map Polynomial.C)
    · intro a b hab
      have H := hf.isUnit_or_isUnit (he.trans (by change Polynomial.C q = Polynomial.C a * Polynomial.C b; rw [hab, map_mul]))
      exact H.imp Polynomial.isUnit_C.mp Polynomial.isUnit_C.mp
  have hroot : q.IsRoot z.2 := by
    have H := (nested_eval_eq F z.1 z.2).trans (hS z hz).1
    change ((f.map (Polynomial.evalRingHom z.2)).eval z.1) = 0 at H
    rw [he, Polynomial.map_C, Polynomial.eval_C] at H
    exact H
  have hdegree : q.natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some
    (Polynomial.degree_eq_one_of_irreducible_of_root hq hroot)
  have hroots : ∀ u ∈ S, u.2 = z.2 := by
    intro u hu
    have H := (nested_eval_eq F u.1 u.2).trans (hS u hu).1
    change ((f.map (Polynomial.evalRingHom u.2)).eval u.1) = 0 at H
    rw [he, Polynomial.map_C, Polynomial.eval_C] at H
    have hz' : z.2 ∈ q.roots := (Polynomial.mem_roots hq.ne_zero).mpr hroot
    have hu' : u.2 ∈ q.roots := (Polynomial.mem_roots hq.ne_zero).mpr H
    have hsroots : q.roots.toFinset.card ≤ 1 :=
      (Multiset.toFinset_card_le q.roots).trans (by simpa [hdegree] using Polynomial.card_roots' q)
    exact Finset.card_le_one.mp hsroots _ (Multiset.mem_toFinset.mpr hu') _ (Multiset.mem_toFinset.mpr hz')
  let g := (nestedEquiv k G).map (Polynomial.evalRingHom z.2)
  have hg : g ≠ 0 := by
    intro hzero
    have hdiv : f ∣ nestedEquiv k G := by
      rw [he]
      apply (Polynomial.C_dvd_iff_dvd_coeff _ _).mpr
      intro i
      have H := congrArg (fun p : Polynomial k => p.coeff i) hzero
      change ((nestedEquiv k G).map (Polynomial.evalRingHom z.2)).coeff i = (0 : Polynomial k).coeff i at H
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at H
      change ((nestedEquiv k G).coeff i).eval z.2 = 0 at H
      have hd : q ∣ (nestedEquiv k G).coeff i := by
        obtain ⟨v, hv⟩ := Polynomial.dvd_iff_isRoot.mpr H
        have hqdiv : Polynomial.X - Polynomial.C z.2 ∣ q := Polynomial.dvd_iff_isRoot.mpr hroot
        have hlin : Irreducible (Polynomial.X - Polynomial.C z.2 : Polynomial k) :=
          (Polynomial.prime_X_sub_C z.2).irreducible
        have hA := hlin.associated_of_dvd hq hqdiv
        exact hA.dvd'.trans ⟨v,hv⟩
      exact hd
    have H := (hf.associated_of_dvd ((MulEquiv.irreducible_iff (nestedEquiv k)).mpr hG) hdiv).map
      (nestedEquiv k).symm.toMonoidHom
    apply hassoc
    change Associated ((nestedEquiv k).symm (nestedEquiv k F)) ((nestedEquiv k).symm (nestedEquiv k G)) at H
    simpa using H
  let A := S.image Prod.fst
  have hc : A.card = S.card := Finset.card_image_iff.mpr (by
    intro u hu v hv he
    exact Prod.ext he ((hroots u hu).trans (hroots v hv).symm))
  have har : A.val ⊆ g.roots := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    apply (Polynomial.mem_roots hg).mpr
    have H := (nested_eval_eq G u.1 u.2).trans (hS u hu).2
    rw [hroots u hu] at H
    exact H
  have hdg : g.natDegree ≤ G.totalDegree := Polynomial.natDegree_map_le.trans (nested_outer_degree_le G)
  have hFd : 1 ≤ F.totalDegree := (irreducible_component_totalDegree_pos F hF)
  rw [← hc]
  exact ((Polynomial.card_le_degree_of_subset_roots har).trans hdg).trans (by
    simpa using Nat.mul_le_mul_right G.totalDegree hFd)

/-- The affine Bézout bound for any finite set of common zeros of two
nonassociated irreducible curves over an algebraically closed field. The
separating projection and nonzero resultant are produced in the proof. -/
theorem irreducible_affine_intersection_card_le {k : Type*} [Field k] [IsAlgClosed k]
    (F G : MvPolynomial (Fin 2) k) (hF : Irreducible F) (hG : Irreducible G)
    (hassoc : ¬ Associated F G) (S : Finset (k × k))
    (hS : ∀ z ∈ S, MvPolynomial.eval ![z.1,z.2] F = 0 ∧ MvPolynomial.eval ![z.1,z.2] G = 0) :
    S.card ≤ F.totalDegree*G.totalDegree := by
  classical
  obtain ⟨c, hc⟩ := exists_separating_shear S
  let e := projectionEquiv c
  let F' := e F
  let G' := e G
  let T := S.image (fun z => (z.2,z.1+c*z.2))
  have hT : ∀ z ∈ T, MvPolynomial.eval ![z.1,z.2] F' = 0 ∧ MvPolynomial.eval ![z.1,z.2] G' = 0 := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(projectionEquiv_eval c u.1 u.2 F).trans (hS u hu).1,
      (projectionEquiv_eval c u.1 u.2 G).trans (hS u hu).2⟩
  have hF' : Irreducible F' := (MulEquiv.irreducible_iff e).mpr hF
  have hG' : Irreducible G' := (MulEquiv.irreducible_iff e).mpr hG
  have hA : ¬ Associated F' G' := by
    intro h
    apply hassoc
    have H := h.map e.symm.toMonoidHom
    change Associated (e.symm (e F)) (e.symm (e G)) at H
    simpa using H
  have hcard := projection_points_card_and_inj c S hc
  have hdegF : F'.totalDegree = F.totalDegree := projectionEquiv_totalDegree c F
  have hdegG : G'.totalDegree = G.totalDegree := projectionEquiv_totalDegree c G
  rw [← hcard.1, ← hdegF, ← hdegG]
  by_cases hf : (nestedEquiv k F').natDegree = 0
  · exact intersection_card_le_of_outer_degree_zero F' G' hF' hG' hA T hT hf
  by_cases hg : (nestedEquiv k G').natDegree = 0
  · simpa [Nat.mul_comm] using intersection_card_le_of_outer_degree_zero G' F' hG' hF'
      (fun h => hA h.symm) T (fun z hz => (hT z hz).symm) hg
  have hn : 0 < (nestedEquiv k F').natDegree := Nat.pos_of_ne_zero hf
  have hm : 0 < (nestedEquiv k G').natDegree := Nat.pos_of_ne_zero hg
  exact common_zero_card_le_degree_product_of_projection F' G' T hT (by omega)
    (nested_resultant_ne_zero_of_irreducible F' G' hF' hG' hn hm hA) hcard.2

end Hilbert326.Revised
