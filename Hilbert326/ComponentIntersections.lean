module

public import Hilbert326.ShearCoordinates
public import Hilbert326.FrobeniusComponents

/-! Numeric intersection bounds for actual normalized components,
including rational points on a nonfixed component. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Finset

/-- Any finite actual intersection of distinct normalized irreducible
components has cardinality at most the product of their actual total degrees. -/
theorem normalized_component_intersection_card_le {k : Type*} [Field k] [IsAlgClosed k]
    (m : MonomialOrder (Fin 2)) (F g h : MvPolynomial (Fin 2) k)
    (hg : g ∈ normalizedComponentSet m F) (hh : h ∈ normalizedComponentSet m F)
    (hne : g ≠ h) (S : Finset (k × k))
    (hS : ∀ z ∈ S, MvPolynomial.eval ![z.1,z.2] g = 0 ∧ MvPolynomial.eval ![z.1,z.2] h = 0) :
    S.card ≤ g.totalDegree*h.totalDegree := by
  apply irreducible_affine_intersection_card_le g h hg.1 hh.1 _ S hS
  intro ha
  exact hne (normalized_component_eq_of_associated m g h hg.2.1 hh.2.1 ha)

/-- The finite rational point set on an actual nonfixed normalized component
is bounded by its intersection with its actual distinct conjugate. -/
theorem nonfixed_component_rational_points_card_le {k K : Type*}
    [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
    (m : MonomialOrder (Fin 2)) (F : MvPolynomial (Fin 2) k) (τ : K ≃ₐ[k] K)
    (g : MvPolynomial (Fin 2) K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F))
    (hne : MvPolynomial.map τ.toRingHom g ≠ g) (S : Finset (k × k))
    (hS : ∀ z ∈ S, MvPolynomial.eval ![algebraMap k K z.1,algebraMap k K z.2] g = 0) :
    S.card ≤ g.totalDegree^2 := by
  classical
  let f (z : k × k) : K × K := (algebraMap k K z.1,algebraMap k K z.2)
  let T := S.image f
  have hf : Function.Injective f := by
    intro z w h
    exact Prod.ext ((algebraMap k K).injective (congrArg Prod.fst h))
      ((algebraMap k K).injective (congrArg Prod.snd h))
  have hc : T.card = S.card := Finset.card_image_iff.mpr hf.injOn
  let h := MvPolynomial.map τ.toRingHom g
  have hh : h ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F) :=
    (normalizedComponentSet_map_iff m F τ g).mpr hg
  have hT : ∀ z ∈ T, MvPolynomial.eval ![z.1,z.2] g = 0 ∧ MvPolynomial.eval ![z.1,z.2] h = 0 := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨hS u hu, ?_⟩
    have H := component_map_eval_rational τ g (![u.1,u.2] : Fin 2 → k)
    have he : (fun i => algebraMap k K ((![u.1,u.2] : Fin 2 → k) i)) =
        (![algebraMap k K u.1,algebraMap k K u.2] : Fin 2 → K) := by
      funext i; fin_cases i <;> simp
    rw [he, hS u hu, map_zero] at H
    exact H
  have hd : h.totalDegree = g.totalDegree := by
    simp only [h, MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective g
      (f := τ.toRingHom) τ.injective]
  have H := normalized_component_intersection_card_le m _ g h hg hh hne.symm T hT
  rw [hc, hd, ← pow_two] at H
  exact H

/-- The actual entire affine intersection of two nonassociated
irreducible curves is finite; this is proved from the finite-set bound. -/
theorem irreducible_affine_intersection_finite {k : Type*} [Field k] [IsAlgClosed k]
    (F G : MvPolynomial (Fin 2) k) (hF : Irreducible F) (hG : Irreducible G)
    (hassoc : ¬ Associated F G) :
    Set.Finite {z : k × k | MvPolynomial.eval ![z.1,z.2] F = 0 ∧
      MvPolynomial.eval ![z.1,z.2] G = 0} := by
  by_contra hi
  obtain ⟨S, hs, hc⟩ := (show Set.Infinite {z : k × k |
    MvPolynomial.eval ![z.1,z.2] F = 0 ∧ MvPolynomial.eval ![z.1,z.2] G = 0} from hi).exists_subset_card_eq
    (F.totalDegree*G.totalDegree+1)
  have H := irreducible_affine_intersection_card_le F G hF hG hassoc S (fun z hz => hs hz)
  omega

/-- The actual complete intersection has its Bézout product-degree count. -/
theorem irreducible_affine_intersection_ncard_le {k : Type*} [Field k] [IsAlgClosed k]
    (F G : MvPolynomial (Fin 2) k) (hF : Irreducible F) (hG : Irreducible G)
    (hassoc : ¬ Associated F G) :
    Set.ncard {z : k × k | MvPolynomial.eval ![z.1,z.2] F = 0 ∧
      MvPolynomial.eval ![z.1,z.2] G = 0} ≤ F.totalDegree*G.totalDegree := by
  classical
  let h := irreducible_affine_intersection_finite F G hF hG hassoc
  rw [Set.ncard_eq_toFinset_card _ h]
  exact irreducible_affine_intersection_card_le F G hF hG hassoc h.toFinset
    (fun z hz => h.mem_toFinset.mp hz)

/-- An entire actual rational point set on a nonfixed component is finite,
even if the ground field is infinite. -/
theorem nonfixed_component_rational_points_finite {k K : Type*}
    [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
    (m : MonomialOrder (Fin 2)) (F : MvPolynomial (Fin 2) k) (τ : K ≃ₐ[k] K)
    (g : MvPolynomial (Fin 2) K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F))
    (hne : MvPolynomial.map τ.toRingHom g ≠ g) :
    Set.Finite {z : k × k | MvPolynomial.eval ![algebraMap k K z.1,algebraMap k K z.2] g = 0} := by
  by_contra hi
  obtain ⟨S, hs, hc⟩ := (show Set.Infinite {z : k × k |
    MvPolynomial.eval ![algebraMap k K z.1,algebraMap k K z.2] g = 0} from hi).exists_subset_card_eq
    (g.totalDegree^2+1)
  have H := nonfixed_component_rational_points_card_le m F τ g hg hne S (fun z hz => hs hz)
  omega

/-- The actual nonfixed-component rational point count has the degree-square bound. -/
theorem nonfixed_component_rational_points_ncard_le {k K : Type*}
    [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
    (m : MonomialOrder (Fin 2)) (F : MvPolynomial (Fin 2) k) (τ : K ≃ₐ[k] K)
    (g : MvPolynomial (Fin 2) K)
    (hg : g ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F))
    (hne : MvPolynomial.map τ.toRingHom g ≠ g) :
    Set.ncard {z : k × k | MvPolynomial.eval ![algebraMap k K z.1,algebraMap k K z.2] g = 0} ≤
      g.totalDegree^2 := by
  classical
  let h := nonfixed_component_rational_points_finite m F τ g hg hne
  rw [Set.ncard_eq_toFinset_card _ h]
  exact nonfixed_component_rational_points_card_le m F τ g hg hne h.toFinset
    (fun z hz => h.mem_toFinset.mp hz)

/-- Summing the actual intersection bounds over a normalized component
family costs at most the square of the sum of their degrees. -/
theorem component_family_intersection_union_card_le {ι k : Type*} [Fintype ι]
    [Field k] [IsAlgClosed k] [DecidableEq k] (m : MonomialOrder (Fin 2))
    (F : MvPolynomial (Fin 2) k) (G : ι → MvPolynomial (Fin 2) k)
    (hG : ∀ i, G i ∈ normalizedComponentSet m F) (hinj : Function.Injective G)
    (S : ι × ι → Finset (k × k))
    (hS : ∀ i j, i ≠ j → ∀ z ∈ S (i,j),
      MvPolynomial.eval ![z.1,z.2] (G i) = 0 ∧ MvPolynomial.eval ![z.1,z.2] (G j) = 0)
    (hdiag : ∀ i, S (i,i) = ∅) :
    ((Finset.univ : Finset (ι × ι)).biUnion S).card ≤ (∑ i : ι, (G i).totalDegree)^2 := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  have hb (i j : ι) : (S (i,j)).card ≤ (G i).totalDegree*(G j).totalDegree := by
    by_cases he : i = j
    · subst j
      simp [hdiag]
    · exact normalized_component_intersection_card_le m F (G i) (G j) (hG i) (hG j)
        (fun h => he (hinj h)) (S (i,j)) (hS i j he)
  calc
    _ ≤ ∑ z : ι × ι, (G z.1).totalDegree*(G z.2).totalDegree :=
      Finset.sum_le_sum (fun z _ => hb z.1 z.2)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Prod.fst, Prod.snd]
      rw [← Finset.sum_mul_sum, pow_two]

/-- The union of rational points on nonfixed actual components is controlled
by the square of the total degree sum, without any estimate for fixed components. -/
theorem nonfixed_component_family_union_card_le {ι k K : Type*} [Fintype ι]
    [Field k] [DecidableEq k] [Field K] [IsAlgClosed K] [Algebra k K]
    (m : MonomialOrder (Fin 2)) (F : MvPolynomial (Fin 2) k) (τ : K ≃ₐ[k] K)
    (G : ι → MvPolynomial (Fin 2) K)
    (hG : ∀ i, G i ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F))
    (S : ι → Finset (k × k))
    (hfixed : ∀ i, MvPolynomial.map τ.toRingHom (G i) = G i → S i = ∅)
    (hS : ∀ i z, z ∈ S i → MvPolynomial.eval ![algebraMap k K z.1,algebraMap k K z.2] (G i) = 0) :
    ((Finset.univ : Finset ι).biUnion S).card ≤ (∑ i : ι, (G i).totalDegree)^2 := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  have hb (i : ι) : (S i).card ≤ (G i).totalDegree^2 := by
    by_cases he : MvPolynomial.map τ.toRingHom (G i) = G i
    · simp [hfixed i he]
    · exact nonfixed_component_rational_points_card_le m F τ (G i) (hG i) he (S i) (hS i)
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  have hsum (i : ι) : (G i).totalDegree ≤ ∑ j : ι, (G j).totalDegree :=
    Finset.single_le_sum (f := fun j : ι => (G j).totalDegree)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  calc
    _ ≤ ∑ i : ι, (G i).totalDegree*(∑ j : ι, (G j).totalDegree) :=
      Finset.sum_le_sum (fun i _ => by simpa [pow_two] using Nat.mul_le_mul_left (G i).totalDegree (hsum i))
    _ = _ := by rw [← Finset.sum_mul, pow_two]

/-- For an actual normalized factor family of a nonzero curve, the
nonfixed-component rational-point union has budget deg(F)². The actual
factorization supplies the degree sum in the proof. -/
theorem nonfixed_actual_factor_family_union_card_le {ι k K : Type*} [Fintype ι]
    [Field k] [DecidableEq k] [Field K] [IsAlgClosed K] [Algebra k K]
    (m : MonomialOrder (Fin 2)) (F : MvPolynomial (Fin 2) k) (hF : F ≠ 0)
    (τ : K ≃ₐ[k] K) (G : ι → MvPolynomial (Fin 2) K)
    (hG : ∀ i, G i ∈ normalizedComponentSet m (MvPolynomial.map (algebraMap k K) F))
    (hprod : MvPolynomial.map (algebraMap k K) F =
      MvPolynomial.C (m.leadingCoeff (MvPolynomial.map (algebraMap k K) F))*∏ i, G i)
    (S : ι → Finset (k × k))
    (hfixed : ∀ i, MvPolynomial.map τ.toRingHom (G i) = G i → S i = ∅)
    (hS : ∀ i z, z ∈ S i → MvPolynomial.eval ![algebraMap k K z.1,algebraMap k K z.2] (G i) = 0) :
    ((Finset.univ : Finset ι).biUnion S).card ≤ F.totalDegree^2 := by
  classical
  have hf : MvPolynomial.map (algebraMap k K) F ≠ 0 := by
    intro hz
    exact hF (MvPolynomial.map_injective (algebraMap k K) (algebraMap k K).injective
      (hz.trans (map_zero _).symm))
  have hd : (∑ i : ι, (G i).totalDegree) = F.totalDegree := by
    have H : (MvPolynomial.map (algebraMap k K) F).totalDegree = ∑ i : ι, (G i).totalDegree := by
      conv_lhs => rw [hprod]
      rw [MvPolynomial.totalDegree_mul_of_isDomain
        (by simpa using m.leadingCoeff_ne_zero_iff.mpr hf)
        (Finset.prod_ne_zero_iff.mpr (fun i _ => (hG i).1.ne_zero)),
        MvPolynomial.totalDegree_C, zero_add,
        component_product_totalDegree Finset.univ G (fun i _ => (hG i).1.ne_zero)]
    have he : (MvPolynomial.map (algebraMap k K) F).totalDegree = F.totalDegree := by
      simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective F (algebraMap k K).injective]
    exact H.symm.trans he
  have H := nonfixed_component_family_union_card_le m F τ G hG S hfixed hS
  rwa [hd] at H

end Hilbert326.Revised
