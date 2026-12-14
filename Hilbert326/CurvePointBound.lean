module

public import Hilbert326.ComponentIntersections
public import Hilbert326.Roots

/-! The finite-field point count of a complete normalized component family. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Finset
open scoped Classical

/-- Prime-field rational points on a polynomial over an extension, in the
variable order `(Y, X)` used for the geometric intersection estimate. -/
def componentRationalPoints (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] (g : MvPolynomial (Fin 2) K) :
    Finset (ZMod p × ZMod p) := by
  classical
  exact univ.filter fun z =>
    MvPolynomial.eval ![algebraMap (ZMod p) K z.1, algebraMap (ZMod p) K z.2] g = 0

private theorem rationalEval_map (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] (h : MvPolynomial (Fin 2) (ZMod p))
    (z : ZMod p × ZMod p) :
    MvPolynomial.eval ![algebraMap (ZMod p) K z.1, algebraMap (ZMod p) K z.2]
      (MvPolynomial.map (algebraMap (ZMod p) K) h) =
      algebraMap (ZMod p) K (MvPolynomial.eval ![z.1, z.2] h) := by
  have hv : (![algebraMap (ZMod p) K z.1, algebraMap (ZMod p) K z.2] : Fin 2 → K) =
      fun i => algebraMap (ZMod p) K ((![z.1,z.2] : Fin 2 → ZMod p) i) := by
    funext i
    fin_cases i <;> simp
  rw [hv, ← MvPolynomial.eval₂_eq_eval_map]
  simpa only [RingHom.comp_id, MvPolynomial.eval₂_id, Function.comp_def] using
    (MvPolynomial.eval₂_comp_left (algebraMap (ZMod p) K) (RingHom.id (ZMod p))
      (![z.1,z.2] : Fin 2 → ZMod p) h).symm

private theorem intCast_comp_primeField (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] :
    Int.castRingHom K = (algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)) :=
  Subsingleton.elim _ _

/-- Evaluate the same integral polynomial over the prime field or its extension.
The coordinate transposition only changes enumeration of the roots. -/
theorem planePoints_card_eq_componentRationalPoints (P : Hilbert326.Bivariate)
    (p : ℕ) [Fact p.Prime] [NeZero p] {K : Type*} [Field K] [Algebra (ZMod p) K] :
    (Hilbert326.planePoints P p).card =
    (componentRationalPoints p (MvPolynomial.map (Int.castRingHom K) P)).card := by
  classical
  let S := componentRationalPoints p (MvPolynomial.map (Int.castRingHom K) P)
  have he (z : ZMod p × ZMod p) : z ∈ S ↔
      MvPolynomial.eval₂ (Int.castRingHom (ZMod p)) ![z.1, z.2] P = 0 := by
    simp only [S, componentRationalPoints, mem_filter, mem_univ, true_and]
    rw [intCast_comp_primeField p, ← MvPolynomial.map_map, rationalEval_map,
      ← MvPolynomial.eval₂_eq_eval_map]
    constructor
    · intro h
      exact (algebraMap (ZMod p) K).injective (by simpa only [map_zero] using h)
    · intro h
      rw [h, map_zero]
  rw [← Hilbert326.sum_fiberRoots]
  change _ = S.card
  rw [Finset.card_eq_sum_card_fiberwise (t := univ) (f := Prod.snd) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Hilbert326.fiberRoots
  apply Finset.card_bij' (fun y _ => (y, x)) (fun z _ => z.1)
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    exact mem_filter.mpr ⟨(he (y, x)).2 hy, rfl⟩
  · intro z hz
    obtain ⟨hz, hx⟩ := mem_filter.mp hz
    simp only [mem_filter, mem_univ, true_and]
    rw [← hx]
    exact (he z).mp hz
  · intro y _
    rfl
  · intro z hz
    exact Prod.ext rfl ((mem_filter.mp hz).2.symm)

/-- The union of the component zero sets is the plane curve zero set whenever
the factorization has a nonzero scalar. -/
theorem componentRationalPoints_factorization (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] (F : MvPolynomial (Fin 2) K)
    (a : K) (ha : a ≠ 0) (S : Finset (MvPolynomial (Fin 2) K))
    (hprod : F = MvPolynomial.C a * ∏ h ∈ S, h) :
    componentRationalPoints p F = S.biUnion (componentRationalPoints p) := by
  classical
  ext z
  simp only [componentRationalPoints, mem_filter, mem_univ, true_and, mem_biUnion]
  rw [hprod]
  change (MvPolynomial.eval ![algebraMap (ZMod p) K z.1, algebraMap (ZMod p) K z.2])
    (MvPolynomial.C a * ∏ h ∈ S, h) = 0 ↔ _
  rw [map_mul, MvPolynomial.eval_C, map_prod, mul_eq_zero, or_iff_right ha]
  exact Finset.prod_eq_zero_iff

/-- Assemble the plane count from a complete reduced factorization.
A fixed component contributes its prime-field point estimate. A nonfixed
component contributes at most its degree squared by intersection with its
distinct Frobenius conjugate. -/
theorem planePoints_le_of_components (P : Hilbert326.Bivariate) (p : ℕ)
    (hp : p.Prime) {K : Type*} [Field K] [IsAlgClosed K] [CharP K p] :
    letI : Fact p.Prime := ⟨hp⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
    ∀ (a : K), a ≠ 0 → ∀ (S : Finset (MvPolynomial (Fin 2) K)),
      (∀ g ∈ S, Irreducible g ∧ MonomialOrder.lex.Monic g) →
      MvPolynomial.map (Int.castRingHom K) P = MvPolynomial.C a * (∏ g ∈ S, g) →
      (∀ g ∈ S, MvPolynomial.map (frobenius K p) g = g →
        ((componentRationalPoints p g).card : ℝ) ≤
          p + 2 * Real.sqrt p * (g.totalDegree : ℝ)^2) →
      ((Hilbert326.planePoints P p).card : ℝ) ≤
        ((S.filter (fun g => MvPolynomial.map (frobenius K p) g = g)).card : ℝ) * p +
          2 * Real.sqrt p * (P.totalDegree : ℝ)^2 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
  intro a ha S hparts hprod hfixed
  let F := MvPolynomial.map (Int.castRingHom (ZMod p)) P
  let Q := MvPolynomial.map (Int.castRingHom K) P
  letI : ExpChar K p := .prime hp
  let τ := FiniteField.frobeniusAlgEquiv (ZMod p) K p
  have hτ : τ.toRingHom = frobenius K p := by
    ext x
    change x ^ Fintype.card (ZMod p) = x ^ p
    rw [ZMod.card]
  have hQ : MvPolynomial.map (algebraMap (ZMod p) K) F = Q := by
    dsimp only [F, Q]
    rw [MvPolynomial.map_map, ← intCast_comp_primeField p]
  have hprodQ : Q = MvPolynomial.C a * ∏ g ∈ S, g := hprod
  have hnorm : ∀ g ∈ S, g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (algebraMap (ZMod p) K) F) := by
    intro g hg
    rw [hQ, hprodQ]
    exact ⟨(hparts g hg).1, (hparts g hg).2,
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (f := id) hg) _⟩
  have hsqrt : 1 ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by
      simpa using (show (1 : ℝ) ≤ p by exact_mod_cast hp.one_le))
  let δ (g : MvPolynomial (Fin 2) K) : ℝ :=
    if MvPolynomial.map (frobenius K p) g = g then p else 0
  have hpoint (g : MvPolynomial (Fin 2) K) (hg : g ∈ S) :
      ((componentRationalPoints p g).card : ℝ) ≤
        δ g + 2 * Real.sqrt p * (g.totalDegree : ℝ)^2 := by
    by_cases hfix : MvPolynomial.map (frobenius K p) g = g
    · simpa [δ, hfix] using hfixed g hg hfix
    · have H := nonfixed_component_rational_points_card_le MonomialOrder.lex F τ g
        (hnorm g hg) (by simpa only [hτ] using hfix) (componentRationalPoints p g)
        (fun z hz => (Finset.mem_filter.mp hz).2)
      have H' : ((componentRationalPoints p g).card : ℝ) ≤ (g.totalDegree : ℝ)^2 := by
        exact_mod_cast H
      have htwo : 1 ≤ 2 * Real.sqrt (p : ℝ) := by linarith
      have herror : (g.totalDegree : ℝ)^2 ≤ 2 * Real.sqrt p * (g.totalDegree : ℝ)^2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right htwo
          (sq_nonneg (g.totalDegree : ℝ))
      simpa only [δ, ite_eq_right hfix, zero_add] using H'.trans herror
  have hdegrees : (∑ g ∈ S, g.totalDegree) ≤ P.totalDegree := by
    have hdegreeQ : Q.totalDegree = ∑ g ∈ S, g.totalDegree := by
      have hC : (MvPolynomial.C a : MvPolynomial (Fin 2) K) ≠ 0 :=
        MvPolynomial.C_ne_zero.mpr ha
      have hS : (∏ g ∈ S, g) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun g hg => (hparts g hg).1.ne_zero
      rw [hprodQ, MvPolynomial.totalDegree_mul_of_isDomain hC hS,
        MvPolynomial.totalDegree_C, zero_add]
      exact component_product_totalDegree S id (fun g hg => (hparts g hg).1.ne_zero)
    rw [← hdegreeQ]
    exact Finset.sup_mono (MvPolynomial.support_map_subset (Int.castRingHom K) P)
  have hdeg (g : MvPolynomial (Fin 2) K) (hg : g ∈ S) :
      (g.totalDegree : ℝ) ≤ P.totalDegree := by
    exact_mod_cast (Finset.single_le_sum (f := fun g => g.totalDegree)
      (fun _ _ => Nat.zero_le _) hg).trans hdegrees
  have hsum :
      (∑ g ∈ S, (g.totalDegree : ℝ)^2) ≤ (P.totalDegree : ℝ)^2 := by
    calc
      _ ≤ ∑ g ∈ S, (g.totalDegree : ℝ) * P.totalDegree := by
        apply Finset.sum_le_sum
        intro g hg
        simpa only [pow_two] using
          mul_le_mul_of_nonneg_left (hdeg g hg) (by positivity)
      _ ≤ _ := by
        rw [← Finset.sum_mul, pow_two]
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast hdegrees
  have hsumδ :
      (∑ g ∈ S, δ g) =
        ((S.filter (fun g => MvPolynomial.map (frobenius K p) g = g)).card : ℝ) * p := by
    unfold δ
    rw [← Finset.sum_filter]
    simp
  rw [planePoints_card_eq_componentRationalPoints P p (K := K)]
  change ((componentRationalPoints p Q).card : ℝ) ≤ _
  rw [componentRationalPoints_factorization p Q a ha S hprodQ]
  calc
    _ ≤ ∑ g ∈ S, ((componentRationalPoints p g).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := S) (t := componentRationalPoints p))
    _ ≤ ∑ g ∈ S, (δ g + 2 * Real.sqrt p * (g.totalDegree : ℝ)^2) :=
      Finset.sum_le_sum hpoint
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, hsumδ, ← Finset.mul_sum]
      have hmul : 0 ≤ 2 * Real.sqrt (p : ℝ) := by positivity
      exact add_le_add_right (mul_le_mul_of_nonneg_left hsum hmul) _

private theorem totalDegree_pos_of_not_unit {K : Type*} [Field K]
    (F : MvPolynomial (Fin 2) K) (hF : F ≠ 0) (hu : ¬ IsUnit F) : 0 < F.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hd
  have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  apply hu
  rw [he]
  exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr
    (fun hz => hF (he.trans (by rw [hz, map_zero]))))

/-- A lower-degree auxiliary curve meets an irreducible affine plane curve in
at most the product of the total degrees, including when the auxiliary
polynomial has repeated factors. -/
theorem affine_intersection_card_le_of_totalDegree_lt {K : Type*} [Field K] [IsAlgClosed K]
    (F G : MvPolynomial (Fin 2) K) (hF : Irreducible F) (hG : G ≠ 0)
    (hdeg : G.totalDegree < F.totalDegree) (S : Finset (K × K))
    (hS : ∀ z ∈ S, MvPolynomial.eval ![z.1,z.2] F = 0 ∧
      MvPolynomial.eval ![z.1,z.2] G = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  suffices H : ∀ (n : ℕ) (Q : MvPolynomial (Fin 2) K), Q.totalDegree = n →
      Q ≠ 0 → Q.totalDegree < F.totalDegree → ∀ A : Finset (K × K),
      (∀ z ∈ A, MvPolynomial.eval ![z.1,z.2] F = 0 ∧ MvPolynomial.eval ![z.1,z.2] Q = 0) →
      A.card ≤ F.totalDegree * Q.totalDegree by
    exact H G.totalDegree G rfl hG hdeg S hS
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Q hQn hQ hlt A hA
    by_cases hu : IsUnit Q
    · have hA0 : A = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact (IsUnit.map (MvPolynomial.eval ![z.1,z.2]) hu).ne_zero (hA z hz).2
      simp [hA0]
    · rcases irreducible_or_factor hu with hir | ⟨U,V,hU,hV,he⟩
      · refine irreducible_affine_intersection_card_le F Q hF hir ?_ A hA
        intro h
        exact hlt.not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h.dvd hQ)
      · have hU0 : U ≠ 0 := fun hz => hQ (by rw [he, hz, zero_mul])
        have hV0 : V ≠ 0 := fun hz => hQ (by rw [he, hz, mul_zero])
        have hUpos := totalDegree_pos_of_not_unit U hU0 hU
        have hVpos := totalDegree_pos_of_not_unit V hV0 hV
        have hsum : Q.totalDegree = U.totalDegree + V.totalDegree := by
          rw [he, MvPolynomial.totalDegree_mul_of_isDomain hU0 hV0]
        let B := A.filter fun z => MvPolynomial.eval ![z.1,z.2] U = 0
        let C := A.filter fun z => MvPolynomial.eval ![z.1,z.2] V = 0
        have hB : B.card ≤ F.totalDegree * U.totalDegree :=
          ih U.totalDegree (by omega) U rfl hU0 (by omega) B (fun z hz =>
            ⟨(hA z (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩)
        have hC : C.card ≤ F.totalDegree * V.totalDegree :=
          ih V.totalDegree (by omega) V rfl hV0 (by omega) C (fun z hz =>
            ⟨(hA z (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp hz).2⟩)
        have hcov : A ⊆ B ∪ C := by
          intro z hz
          have hzero := (hA z hz).2
          rw [he, map_mul, mul_eq_zero] at hzero
          exact Finset.mem_union.mpr (hzero.imp (fun h => Finset.mem_filter.mpr ⟨hz,h⟩)
            (fun h => Finset.mem_filter.mpr ⟨hz,h⟩))
        calc
          _ ≤ (B ∪ C).card := Finset.card_le_card hcov
          _ ≤ B.card + C.card := Finset.card_union_le B C
          _ ≤ _ := by
            rw [hsum, Nat.mul_add]
            omega

private theorem pderiv_totalDegree_le {K : Type*} [Field K] (i : Fin 2)
    (F : MvPolynomial (Fin 2) K) :
    (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hne : F.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro hz
    apply MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv, hz, zero_mul]
  have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  have hsum (n : Fin 2 →₀ ℕ) : n.sum (fun _ e => e) = n 0 + n 1 := by
    simp [Finsupp.sum_fintype, Fin.sum_univ_two]
  rw [hsum] at hd ⊢
  fin_cases i <;> simp at hd <;> omega

private theorem exists_nonzero_pderiv {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (F : MvPolynomial (Fin 2) K) (hF : Irreducible F) (hp : F.totalDegree < p) :
    ∃ i : Fin 2, MvPolynomial.pderiv i F ≠ 0 := by
  classical
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup F.support
    (MvPolynomial.support_nonempty.mpr hF.ne_zero) (fun n => n.sum (fun _ e => e))
  have hpos := irreducible_component_totalDegree_pos F hF
  have ht : m.sum (fun _ e => e) = F.totalDegree := he.symm
  have hsum : m 0 + m 1 = F.totalDegree := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using ht
  have hi : ∃ i : Fin 2, 0 < m i := by
    by_cases hm0 : 0 < m 0
    · exact ⟨0, hm0⟩
    · exact ⟨1, by omega⟩
  obtain ⟨i, hi⟩ := hi
  let n := m - Finsupp.single i 1
  have hn : n + Finsupp.single i 1 = m := by
    ext j
    by_cases hji : j = i
    · subst j
      simpa [n, Finsupp.sub_apply] using (show m i - 1 + 1 = m i by omega)
    · simp [n, Finsupp.single_eq_of_ne hji]
  have hni : n i + 1 = m i := by
    simpa using DFunLike.congr_fun hn i
  have him : m i < p := by
    have hle := (MvPolynomial.le_degreeOf_of_mem_support i hm).trans
      (MvPolynomial.degreeOf_le_totalDegree F i)
    omega
  have hcast : (m i : K) ≠ 0 :=
    fun h => (Nat.not_le_of_gt him) (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff K p (m i)).mp h))
  refine ⟨i, fun h => ?_⟩
  have H := congrArg (fun q : MvPolynomial (Fin 2) K => q.coeff n) h
  rw [MvPolynomial.coeff_pderiv, hn, AddMonoidAlgebra.coeff_zero] at H
  have hone : (1 : K) = ((1 : ℕ) : K) := Nat.cast_one.symm
  rw [hone, ← Nat.cast_add, hni] at H
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) hcast
    (by simpa only [Finsupp.zero_apply] using H)

/-- An irreducible plane curve of degree below the characteristic has at
most `e(e-1)` affine singular points over the algebraic closure. -/
theorem affine_singular_points_card_le {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] (F : MvPolynomial (Fin 2) K)
    (hF : Irreducible F) (hp : F.totalDegree < p) (S : Finset (K × K))
    (hS : ∀ z ∈ S, MvPolynomial.eval ![z.1,z.2] F = 0 ∧
      ∀ i : Fin 2, MvPolynomial.eval ![z.1,z.2] (MvPolynomial.pderiv i F) = 0) :
    S.card ≤ F.totalDegree * (F.totalDegree - 1) := by
  obtain ⟨i, hi⟩ := exists_nonzero_pderiv F hF hp
  have hdeg := pderiv_totalDegree_le i F
  have hpos := irreducible_component_totalDegree_pos F hF
  exact (affine_intersection_card_le_of_totalDegree_lt F _ hF hi (by omega) S
    (fun z hz => ⟨(hS z hz).1, (hS z hz).2 i⟩)).trans (Nat.mul_le_mul_left _ hdeg)

/-- All affine geometric points where the polynomial and both partial
derivatives vanish. -/
def affineSingularPoints {K : Type*} [Field K] (F : MvPolynomial (Fin 2) K) :
    Set (K × K) :=
  {z | MvPolynomial.eval ![z.1,z.2] F = 0 ∧
    ∀ i : Fin 2, MvPolynomial.eval ![z.1,z.2] (MvPolynomial.pderiv i F) = 0}

/-- The full geometric singular set is finite and obeys the degree bound. -/
theorem affine_singular_points_ncard_le {K : Type*} [Field K] [IsAlgClosed K]
    {p : ℕ} [CharP K p] (F : MvPolynomial (Fin 2) K)
    (hF : Irreducible F) (hp : F.totalDegree < p) :
    (affineSingularPoints F).Finite ∧
      (affineSingularPoints F).ncard ≤ F.totalDegree * (F.totalDegree - 1) := by
  classical
  have hfin : (affineSingularPoints F).Finite := by
    by_contra hi
    obtain ⟨S, hS, hc⟩ := (show (affineSingularPoints F).Infinite from hi).exists_subset_card_eq
      (F.totalDegree * (F.totalDegree - 1) + 1)
    have H := affine_singular_points_card_le F hF hp S (fun z hz => hS hz)
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact affine_singular_points_card_le F hF hp hfin.toFinset (fun z hz => hfin.mem_toFinset.mp hz)

end Hilbert326.Revised
