module

public import Hilbert326.CurvePointBound

/-! Homogenization in the first projective coordinate, the affine coordinate
ring, and point comparison on a standard open chart. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Finset

/-- Homogenize a polynomial in two variables in projective coordinate zero. -/
def planeHomogenize {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin 2) k) :
    MvPolynomial (Fin 3) k :=
  ∑ m ∈ f.support, X 0 ^ (f.totalDegree - m.degree) *
    rename Fin.succ (monomial m (f.coeff m))

/-- The standard affine chart obtained by setting coordinate zero to one. -/
def planeDehomogenize (k : Type*) [CommSemiring k] :
    MvPolynomial (Fin 3) k →ₐ[k] MvPolynomial (Fin 2) k :=
  MvPolynomial.aeval (Fin.cases 1 MvPolynomial.X)

theorem planeHomogenize_isHomogeneous {k : Type*} [CommSemiring k]
    (f : MvPolynomial (Fin 2) k) : (planeHomogenize f).IsHomogeneous f.totalDegree := by
  classical
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hle : m.degree ≤ f.totalDegree := by
    simpa only [Finsupp.degree_apply, Finsupp.sum] using MvPolynomial.le_totalDegree hm
  have hm1 := MvPolynomial.isHomogeneous_monomial (f.coeff m) (n := m.degree) rfl
  have hm2 := hm1.rename_isHomogeneous (f := Fin.succ)
  have hm3 := (MvPolynomial.isHomogeneous_X_pow (R := k) (0 : Fin 3)
    (f.totalDegree - m.degree)).mul hm2
  rwa [Nat.sub_add_cancel hle] at hm3

private theorem planeDehomogenize_rename {k : Type*} [CommSemiring k]
    (f : MvPolynomial (Fin 2) k) : planeDehomogenize k (rename Fin.succ f) = f := by
  unfold planeDehomogenize
  rw [MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_X_left_apply f

/-- On the standard affine chart, homogenization restricts to the input equation. -/
@[simp] theorem planeDehomogenize_planeHomogenize {k : Type*} [CommSemiring k]
    (f : MvPolynomial (Fin 2) k) : planeDehomogenize k (planeHomogenize f) = f := by
  classical
  unfold planeHomogenize
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_mul, map_pow, planeDehomogenize_rename]
  simp [planeDehomogenize]

/-- Setting the first coordinate to one cannot raise total degree. -/
theorem planeDehomogenize_totalDegree_le {k : Type*} [Field k]
    (F : MvPolynomial (Fin 3) k) : (planeDehomogenize k F).totalDegree ≤ F.totalDegree := by
  classical
  let g : Fin 3 → MvPolynomial (Fin 2) k := Fin.cases 1 MvPolynomial.X
  have hg (i : Fin 3) : (g i).totalDegree ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (1 : MvPolynomial (Fin 2) k).totalDegree ≤ 1
      simp
    · change (X j : MvPolynomial (Fin 2) k).totalDegree ≤ 1
      simp
  change (MvPolynomial.aeval g F).totalDegree ≤ F.totalDegree
  conv_lhs => rw [F.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ m.support, m i * 1 := Finset.sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ ≤ _ := by
      simpa only [mul_one, Finsupp.sum] using MvPolynomial.le_totalDegree hm

theorem planeHomogenize_totalDegree {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k)
    (hf : f ≠ 0) : (planeHomogenize f).totalDegree = f.totalDegree := by
  apply (planeHomogenize_isHomogeneous f).totalDegree
  intro h
  apply hf
  rw [← planeDehomogenize_planeHomogenize f, h, map_zero]

private theorem planeHomogenize_factor_degree {k : Type*} [Field k]
    (f : MvPolynomial (Fin 2) k) (hf : f ≠ 0) (A B : MvPolynomial (Fin 3) k)
    (hprod : planeHomogenize f = A * B) :
    (planeDehomogenize k A).totalDegree = A.totalDegree ∧
      (planeDehomogenize k B).totalDegree = B.totalDegree := by
  have hab : f = planeDehomogenize k A * planeDehomogenize k B := by
    rw [← map_mul, ← hprod, planeDehomogenize_planeHomogenize]
  have ha0 : planeDehomogenize k A ≠ 0 := fun h => hf (by rw [hab, h, zero_mul])
  have hb0 : planeDehomogenize k B ≠ 0 := fun h => hf (by rw [hab, h, mul_zero])
  have ha : A ≠ 0 := fun h => ha0 (by rw [h, map_zero])
  have hb : B ≠ 0 := fun h => hb0 (by rw [h, map_zero])
  have hd : f.totalDegree = A.totalDegree + B.totalDegree := by
    rw [← planeHomogenize_totalDegree f hf, hprod, MvPolynomial.totalDegree_mul_of_isDomain ha hb]
  have hd' : f.totalDegree =
      (planeDehomogenize k A).totalDegree + (planeDehomogenize k B).totalDegree := by
    conv_lhs => rw [hab]
    exact MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0
  have hA := planeDehomogenize_totalDegree_le A
  have hB := planeDehomogenize_totalDegree_le B
  exact ⟨by omega, by omega⟩

/-- Homogenization of the full degree preserves irreducibility. -/
theorem planeHomogenize_irreducible {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k)
    (hf : Irreducible f) : Irreducible (planeHomogenize f) := by
  constructor
  · intro h
    exact hf.not_isUnit (by simpa using h.map (planeDehomogenize k))
  · intro A B hprod
    have hab : f = planeDehomogenize k A * planeDehomogenize k B := by
      rw [← map_mul, ← hprod, planeDehomogenize_planeHomogenize]
    obtain ⟨hA, hB⟩ := planeHomogenize_factor_degree f hf.ne_zero A B hprod
    have hu (Q : MvPolynomial (Fin 3) k)
        (hQ : (planeDehomogenize k Q).totalDegree = Q.totalDegree)
        (hu : IsUnit (planeDehomogenize k Q)) : IsUnit Q := by
      have hQ0 : Q ≠ 0 := fun hz => hu.ne_zero (by rw [hz, map_zero])
      have hd := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (hQ.symm.trans hd)
      rw [hc]
      exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr
        (fun h => hQ0 (hc.trans (by rw [h, map_zero]))))
    exact (hf.isUnit_or_isUnit hab).imp (hu A hA) (hu B hB)

/-- Its homogenizing coordinate does not divide the full-degree homogenization. -/
theorem X_zero_not_dvd_planeHomogenize {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k)
    (hf : f ≠ 0) : ¬ (X 0 : MvPolynomial (Fin 3) k) ∣ planeHomogenize f := by
  rintro ⟨B, hprod⟩
  have h := (planeHomogenize_factor_degree f hf _ B hprod).1
  simp [planeDehomogenize] at h

/-- Homogenization commutes with an injective change of coefficient fields. -/
theorem map_planeHomogenize {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) (f : MvPolynomial (Fin 2) k) :
    MvPolynomial.map φ (planeHomogenize f) = planeHomogenize (MvPolynomial.map φ f) := by
  classical
  have hf : (MvPolynomial.map φ f).totalDegree = f.totalDegree := by
    simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective f φ.injective]
  unfold planeHomogenize
  rw [map_sum, MvPolynomial.support_map_of_injective f φ.injective, hf]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_rename,
    MvPolynomial.map_monomial, MvPolynomial.coeff_map]

/-- Absolute irreducibility survives full-degree homogenization. -/
theorem map_planeHomogenize_irreducible {k K : Type*} [Field k] [Field K]
    (φ : k →+* K) (f : MvPolynomial (Fin 2) k) (hf : Irreducible (MvPolynomial.map φ f)) :
    Irreducible (MvPolynomial.map φ (planeHomogenize f)) := by
  rw [map_planeHomogenize]
  exact planeHomogenize_irreducible _ hf


/-- An irreducible image under an extension of coefficient fields comes from
an irreducible polynomial over the original field. -/
theorem irreducible_of_irreducible_coefficient_map {σ k K : Type*} [Field k] [Field K]
    (φ : k →+* K) (f : MvPolynomial σ k) (h : Irreducible (MvPolynomial.map φ f)) :
    Irreducible f := by
  letI : IsLocalHom (MvPolynomial.map (σ := σ) φ) := by
      constructor
      intro q hq
      have hn : q ≠ 0 := fun hz => hq.ne_zero (by rw [hz, map_zero])
      have hdeg : q.totalDegree = 0 := by
        have hdeg' := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hq).2
        simpa only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective q φ.injective]
          using hdeg'
      have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
      rw [hc]
      exact IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr
        (fun hz => hn (hc.trans (by rw [hz, map_zero]))))
  exact Irreducible.of_map h

/-- Coordinate ring of the affine plane equation `f = 0`. -/
abbrev planeCoordinateRing {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k) :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {f}

/-- Points satisfying the affine equation over a specified coefficient extension. -/
abbrev planeAffineZeros {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k)
    (K : Type*) [Field K] [Algebra k K] :=
  {z : K × K // MvPolynomial.aeval ![z.1, z.2] f = 0}

def planeAffineZeroAlgHom {k K : Type*} [Field k] [Field K] [Algebra k K]
    (f : MvPolynomial (Fin 2) k) (z : planeAffineZeros f K) :
    planeCoordinateRing f →ₐ[k] K :=
  Ideal.Quotient.liftₐ (Ideal.span {f}) (MvPolynomial.aeval ![z.val.1,z.val.2])
    (by
      intro g hg
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hg
      rw [map_mul, z.property, zero_mul])

private theorem planeAffineZeroAlgHom_comp {k K : Type*} [Field k] [Field K] [Algebra k K]
    (f : MvPolynomial (Fin 2) k) (z : planeAffineZeros f K) :
    (planeAffineZeroAlgHom f z).comp (Ideal.Quotient.mkₐ k (Ideal.span {f})) =
      MvPolynomial.aeval ![z.val.1,z.val.2] := by
  unfold planeAffineZeroAlgHom
  exact Ideal.Quotient.liftₐ_comp _ _ _

/-- Evaluating a polynomial class at a point agrees with evaluating its representative. -/
theorem planeAffineZeroAlgHom_apply_mk {k K : Type*} [Field k] [Field K] [Algebra k K]
    (f : MvPolynomial (Fin 2) k) (z : planeAffineZeros f K) (g : MvPolynomial (Fin 2) k) :
    planeAffineZeroAlgHom f z (Ideal.Quotient.mk (Ideal.span {f}) g) =
      MvPolynomial.aeval ![z.val.1,z.val.2] g :=
  DFunLike.congr_fun (planeAffineZeroAlgHom_comp f z) g

def planeCoordinateAlgHom_coordinates {k K : Type*} [Field k] [Field K] [Algebra k K]
    (f : MvPolynomial (Fin 2) k) (ψ : planeCoordinateRing f →ₐ[k] K) : K × K :=
  (ψ (Ideal.Quotient.mk (Ideal.span {f}) (X 0)),
    ψ (Ideal.Quotient.mk (Ideal.span {f}) (X 1)))

private theorem planeCoordinateAlgHom_aeval {k K : Type*} [Field k] [Field K] [Algebra k K]
    (f : MvPolynomial (Fin 2) k) (ψ : planeCoordinateRing f →ₐ[k] K) :
    MvPolynomial.aeval ![(planeCoordinateAlgHom_coordinates f ψ).1,
      (planeCoordinateAlgHom_coordinates f ψ).2] =
      ψ.comp (Ideal.Quotient.mkₐ k (Ideal.span {f})) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [planeCoordinateAlgHom_coordinates, MvPolynomial.aeval_X]

/-- A zero of the affine equation is exactly an algebra map from its
coordinate ring, with the coordinates obtained by evaluating the two classes of variables. -/
def planeAffineZerosEquivAlgHom {k K : Type*} [Field k] [Field K] [Algebra k K]
    (f : MvPolynomial (Fin 2) k) : planeAffineZeros f K ≃ (planeCoordinateRing f →ₐ[k] K) where
  toFun := planeAffineZeroAlgHom f
  invFun ψ := ⟨planeCoordinateAlgHom_coordinates f ψ, by
    have h := DFunLike.congr_fun (planeCoordinateAlgHom_aeval f ψ) f
    have hf : Ideal.Quotient.mkₐ k (Ideal.span {f}) f = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simpa only [AlgHom.comp_apply, hf, map_zero] using h⟩
  left_inv := by
    intro z
    apply Subtype.ext
    apply Prod.ext
    · change (planeAffineZeroAlgHom f z) (Ideal.Quotient.mkₐ k (Ideal.span {f}) (X 0)) = z.val.1
      rw [← AlgHom.comp_apply, planeAffineZeroAlgHom_comp, MvPolynomial.aeval_X]
      rfl
    · change (planeAffineZeroAlgHom f z) (Ideal.Quotient.mkₐ k (Ideal.span {f}) (X 1)) = z.val.2
      rw [← AlgHom.comp_apply, planeAffineZeroAlgHom_comp, MvPolynomial.aeval_X]
      rfl
  right_inv := by
    intro ψ
    apply Ideal.Quotient.algHom_ext
    rw [planeAffineZeroAlgHom_comp]
    exact planeCoordinateAlgHom_aeval f ψ

open AlgebraicGeometry CategoryTheory

universe u

/-- The affine structure morphism of the plane equation over the coefficient field. -/
def planeAffineToSpec {k : Type u} [Field k] (f : MvPolynomial (Fin 2) k) :
    Spec (CommRingCat.of (planeCoordinateRing f)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (planeCoordinateRing f)))

/-- The coordinate description of actual scheme points of the affine equation. -/
def planeAffineZerosEquivSpecHom {k K : Type u} [Field k] [Field K] [Algebra k K]
    (f : MvPolynomial (Fin 2) k) : planeAffineZeros f K ≃
    {g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (planeCoordinateRing f)) //
      g ≫ planeAffineToSpec f = Spec.map (CommRingCat.ofHom (algebraMap k K))} :=
  (planeAffineZerosEquivAlgHom f).trans {
    toFun := fun ψ => ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom), by
      unfold planeAffineToSpec
      rw [← Spec.map_comp]
      congr 1
      ext a
      exact ψ.commutes a⟩
    invFun := fun g =>
      { (Spec.preimage g.val).hom with
        commutes' := by
          have h : CommRingCat.ofHom (algebraMap k (planeCoordinateRing f)) ≫ Spec.preimage g.val =
              CommRingCat.ofHom (algebraMap k K) := by
            apply Spec.map_injective
            rw [Spec.map_comp, Spec.map_preimage]
            exact g.property
          intro a
          exact congrArg (fun φ => φ.hom a) h }
    left_inv := fun ψ => by
      apply AlgHom.toRingHom_injective
      change (Spec.preimage (Spec.map (CommRingCat.ofHom ψ.toRingHom))).hom = ψ.toRingHom
      rw [Spec.preimage_map]
      rfl
    right_inv := fun g => Subtype.ext (Spec.map_preimage g.val)
  }


/-- For a finite field of values, the cardinality of the affine scheme's
relative point type is the coordinate zero count. -/
theorem natCard_planeAffineSpecHom {k K : Type u} [Field k] [Field K] [Fintype K]
    [Algebra k K] (f : MvPolynomial (Fin 2) k) :
    letI := Classical.propDecidable
    Nat.card {g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (planeCoordinateRing f)) //
      g ≫ planeAffineToSpec f = Spec.map (CommRingCat.ofHom (algebraMap k K))} =
    ((univ : Finset (K × K)).filter fun z => MvPolynomial.aeval ![z.1, z.2] f = 0).card := by
  classical
  let S := (univ : Finset (K × K)).filter fun z => MvPolynomial.aeval ![z.1, z.2] f = 0
  let e : planeAffineZeros f K ≃ {z : K × K // z ∈ S} :=
    Equiv.subtypeEquivRight fun z => by simp [S]
  rw [Nat.card_congr (planeAffineZerosEquivSpecHom f (K := K)).symm,
    Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

def liftSchemeHomOnOpen {W X Y : Scheme.{u}} (φ : X ⟶ Y) (U : Y.Opens)
    [IsIso (φ ∣_ U)] (g : W ⟶ Y) (h : Set.range g ⊆ Set.range U.ι) : W ⟶ X :=
  IsOpenImmersion.lift U.ι g h ≫ inv (φ ∣_ U) ≫ (φ ⁻¹ᵁ U).ι

private theorem liftSchemeHomOnOpen_comp {W X Y : Scheme.{u}} (φ : X ⟶ Y) (U : Y.Opens)
    [IsIso (φ ∣_ U)] (g : W ⟶ Y) (h : Set.range g ⊆ Set.range U.ι) :
    liftSchemeHomOnOpen φ U g h ≫ φ = g := by
  unfold liftSchemeHomOnOpen
  simp only [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc,
    IsOpenImmersion.lift_fac]

/-- A morphism that is an isomorphism over an open subset lifts relative
points in that open subset injectively. This applies to the regular open of
a curve and its normalization. -/
def liftRelativePointsOnOpen {W X Y B : Scheme.{u}} (φ : X ⟶ Y) (U : Y.Opens)
    [IsIso (φ ∣_ U)] (f : Y ⟶ B) (b : W ⟶ B) :
    {g : W ⟶ Y // g ≫ f = b ∧ Set.range g ⊆ Set.range U.ι} ↪
      {g : W ⟶ X // g ≫ (φ ≫ f) = b} where
  toFun g := ⟨liftSchemeHomOnOpen φ U g.val g.property.2, by
    rw [← Category.assoc, liftSchemeHomOnOpen_comp, g.property.1]⟩
  inj' := by
    intro g h e
    apply Subtype.ext
    have H := congrArg (fun G : {G : W ⟶ X // G ≫ (φ ≫ f) = b} => G.val ≫ φ) e
    change liftSchemeHomOnOpen φ U g.val g.property.2 ≫ φ =
      liftSchemeHomOnOpen φ U h.val h.property.2 ≫ φ at H
    simpa only [liftSchemeHomOnOpen_comp] using H


/-- The projective coordinates used by the zero chart are `[1 : y : x]`. -/
theorem planeDehomogenize_eq_aeval_vector {k : Type*} [CommSemiring k]
    (F : MvPolynomial (Fin 3) k) :
    planeDehomogenize k F =
      MvPolynomial.aeval ![1, MvPolynomial.X (0 : Fin 2), MvPolynomial.X (1 : Fin 2)] F := by
  have h : (Fin.cases 1 MvPolynomial.X : Fin 3 → MvPolynomial (Fin 2) k) =
      ![1, MvPolynomial.X 0, MvPolynomial.X 1] := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (fun v => MvPolynomial.aeval v F) h

/-- Full-degree homogenization is never a scalar multiple of the
homogenizing coordinate when the affine equation is nonzero. -/
theorem planeHomogenize_ne_C_mul_X_zero {k : Type*} [Field k] (f : MvPolynomial (Fin 2) k)
    (hf : f ≠ 0) (a : k) : planeHomogenize f ≠ MvPolynomial.C a * MvPolynomial.X 0 := by
  intro h
  exact X_zero_not_dvd_planeHomogenize f hf ⟨MvPolynomial.C a, h.trans (mul_comm _ _)⟩

private theorem eval_map_at_primeField_point (p : ℕ) [Fact p.Prime] {K : Type*}
    [Field K] [Algebra (ZMod p) K] (f : MvPolynomial (Fin 2) (ZMod p))
    (z : ZMod p × ZMod p) :
    MvPolynomial.eval ![algebraMap (ZMod p) K z.1, algebraMap (ZMod p) K z.2]
      (MvPolynomial.map (algebraMap (ZMod p) K) f) =
      algebraMap (ZMod p) K (MvPolynomial.aeval ![z.1, z.2] f) := by
  have hvec : (![algebraMap (ZMod p) K z.1, algebraMap (ZMod p) K z.2] : Fin 2 → K) =
      fun i => algebraMap (ZMod p) K ((![z.1,z.2] : Fin 2 → ZMod p) i) := by
    funext i
    fin_cases i <;> simp
  rw [hvec, ← MvPolynomial.eval₂_eq_eval_map, MvPolynomial.aeval_eq_eval]
  simpa only [RingHom.comp_id, MvPolynomial.eval₂_id, Function.comp_def] using
    (MvPolynomial.eval₂_comp_left (algebraMap (ZMod p) K) (RingHom.id (ZMod p))
      (![z.1,z.2] : Fin 2 → ZMod p) f).symm

/-- Counting prime-field points on a component after coefficient extension
agrees exactly with counting points on its affine scheme over the prime field. -/
theorem card_componentRationalPoints_eq_natCard_planeAffineSpecHom
    (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    (f : MvPolynomial (Fin 2) (ZMod p)) :
    (componentRationalPoints p (MvPolynomial.map (algebraMap (ZMod p) K) f)).card =
      Nat.card {g : Spec (CommRingCat.of (ZMod p)) ⟶ Spec (CommRingCat.of (planeCoordinateRing f)) //
        g ≫ planeAffineToSpec f = Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (ZMod p)))} := by
  classical
  rw [natCard_planeAffineSpecHom]
  congr 1
  ext z
  simp only [componentRationalPoints, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [eval_map_at_primeField_point p f z]
  constructor
  · intro h
    exact (algebraMap (ZMod p) K).injective (by simpa only [map_zero] using h)
  · intro h
    rw [h, map_zero]


/-- Affine prime-field points where at least one partial derivative is nonzero. -/
abbrev nonsingularPrimeAffineZeros (p : ℕ) [Fact p.Prime]
    (f : MvPolynomial (Fin 2) (ZMod p)) :=
  {z : planeAffineZeros f (ZMod p) //
    ∃ i : Fin 2, MvPolynomial.aeval ![z.val.1, z.val.2] (MvPolynomial.pderiv i f) ≠ 0}

/-- An injection of nonsingular prime-field points into a finite point type
bounds the entire affine point count, with the degree-product correction for
singular points. -/
theorem card_componentRationalPoints_le_of_nonsingular_embedding
    (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [IsAlgClosed K] [Algebra (ZMod p) K]
    (f : MvPolynomial (Fin 2) (ZMod p))
    (hf : Irreducible (MvPolynomial.map (algebraMap (ZMod p) K) f))
    (hp : f.totalDegree < p)
    {A : Type*} [Finite A] (j : nonsingularPrimeAffineZeros p f ↪ A) :
    (componentRationalPoints p (MvPolynomial.map (algebraMap (ZMod p) K) f)).card ≤
      Nat.card A + f.totalDegree * (f.totalDegree - 1) := by
  classical
  letI : CharP K p := charP_of_injective_algebraMap' (ZMod p) p
  let φ := algebraMap (ZMod p) K
  let F := MvPolynomial.map φ f
  let P (z : planeAffineZeros f (ZMod p)) : Prop :=
    ∃ i : Fin 2, MvPolynomial.aeval ![z.val.1, z.val.2] (MvPolynomial.pderiv i f) ≠ 0
  have hd : F.totalDegree = f.totalDegree := by
    exact congrArg (fun S : Finset (Fin 2 →₀ ℕ) => S.sup (fun m => m.sum fun _ n => n))
      (MvPolynomial.support_map_of_injective f φ.injective)
  have hFp : F.totalDegree < p := by rw [hd]; exact hp
  obtain ⟨hfin, hbound⟩ := affine_singular_points_ncard_le F hf hFp
  letI : Finite (affineSingularPoints F) := hfin.to_subtype
  let ι : {z : planeAffineZeros f (ZMod p) // ¬ P z} → affineSingularPoints F :=
    fun z => ⟨(φ z.val.val.1, φ z.val.val.2), by
      constructor
      · have h := eval_map_at_primeField_point p (K := K) f z.val.val
        simpa only [z.val.property, map_zero] using h
      · intro i
        have hz : MvPolynomial.aeval ![z.val.val.1,z.val.val.2]
            (MvPolynomial.pderiv i f) = 0 := by
          by_contra hn
          exact z.property ⟨i, hn⟩
        change MvPolynomial.eval ![φ z.val.val.1, φ z.val.val.2]
          (MvPolynomial.pderiv i (MvPolynomial.map φ f)) = 0
        have h := eval_map_at_primeField_point p (K := K) (MvPolynomial.pderiv i f) z.val.val
        rw [MvPolynomial.pderiv_map]
        simpa only [hz, map_zero] using h⟩
  have hι : Function.Injective ι := by
    intro z w h
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact φ.injective (congrArg (fun t : affineSingularPoints F => t.val.1) h)
    · exact φ.injective (congrArg (fun t : affineSingularPoints F => t.val.2) h)
  have hsing : Nat.card {z : planeAffineZeros f (ZMod p) // ¬ P z} ≤
      f.totalDegree * (f.totalDegree - 1) := by
    refine (Nat.card_le_card_of_injective ι hι).trans ?_
    rw [Nat.card_coe_set_eq, ← hd]
    exact hbound
  have hsmooth : Nat.card {z : planeAffineZeros f (ZMod p) // P z} ≤ Nat.card A :=
    Nat.card_le_card_of_injective j j.injective
  calc
    _ = Nat.card (planeAffineZeros f (ZMod p)) :=
      (card_componentRationalPoints_eq_natCard_planeAffineSpecHom p (K := K) f).trans
        (Nat.card_congr (planeAffineZerosEquivSpecHom f (K := ZMod p)).symm)
    _ = Nat.card {z : planeAffineZeros f (ZMod p) // P z} +
        Nat.card {z : planeAffineZeros f (ZMod p) // ¬ P z} := by
      rw [← Nat.card_congr (Equiv.sumCompl P), Nat.card_sum]
    _ ≤ _ := Nat.add_le_add hsmooth hsing


/-- A Weil estimate for a finite point type receiving all nonsingular affine
points, together with the genus bound, gives the error scale used for a
Frobenius-fixed component. -/
theorem componentRationalPoints_le_of_weil_bound
    (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [IsAlgClosed K] [Algebra (ZMod p) K]
    (f : MvPolynomial (Fin 2) (ZMod p))
    (hf : Irreducible (MvPolynomial.map (algebraMap (ZMod p) K) f))
    (hp : f.totalDegree < p) {A : Type*} [Finite A]
    (j : nonsingularPrimeAffineZeros p f ↪ A) (g : ℕ)
    (hgenus : g ≤ (f.totalDegree - 1) * (f.totalDegree - 2) / 2)
    (hWeil : (Nat.card A : ℝ) ≤ p + 1 + 2 * g * Real.sqrt p) :
    ((componentRationalPoints p (MvPolynomial.map (algebraMap (ZMod p) K) f)).card : ℝ) ≤
      p + 2 * Real.sqrt p * (f.totalDegree : ℝ)^2 := by
  let d := f.totalDegree
  let E := (d - 1) * (d - 2)
  let s := Real.sqrt (p : ℝ)
  have h1 : 1 ≤ d := by
    have h := irreducible_component_totalDegree_pos _ hf
    simpa only [d, MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective f (algebraMap (ZMod p) K).injective] using
        Nat.succ_le_of_lt h
  have hs : 1 ≤ s := (Real.le_sqrt (by norm_num) (by positivity)).2 (by
    simpa using (show (1 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).one_le))
  have hE : E + 1 ≤ d^2 := by
    calc
      _ ≤ (d - 1) * d + d :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) h1
      _ = d^2 := by rw [pow_two, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
  have hgenus' : 2 * g ≤ E :=
    (Nat.mul_le_mul_left 2 hgenus).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self E 2)
  have hgeom : 2 * (g : ℝ) * s ≤ (E : ℝ) * s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hgenus') (by positivity)
  have hgeom' : (Nat.card A : ℝ) ≤ p + ((E : ℝ) + 1) * s := by
    have hW : (Nat.card A : ℝ) ≤ p + 1 + 2 * g * s := hWeil
    linarith
  have hD : ((E : ℝ) + 1) * s ≤ (d : ℝ)^2 * s :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hE) (by positivity)
  have hsing : ((d * (d - 1) : ℕ) : ℝ) ≤ (d : ℝ)^2 * s := by
    have hN : d * (d - 1) ≤ d^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hR : ((d * (d - 1) : ℕ) : ℝ) ≤ (d : ℝ)^2 := by exact_mod_cast hN
    exact hR.trans (le_mul_of_one_le_right (sq_nonneg _) hs)
  have hcount := card_componentRationalPoints_le_of_nonsingular_embedding p f hf hp j
  calc
    _ ≤ (Nat.card A : ℝ) + ((d * (d - 1) : ℕ) : ℝ) := by
      exact_mod_cast hcount
    _ ≤ (p + ((E : ℝ) + 1) * s) + (d : ℝ)^2 * s := add_le_add hgeom' hsing
    _ ≤ (p + (d : ℝ)^2 * s) + (d : ℝ)^2 * s := add_le_add_left (add_le_add_right hD _) _
    _ = _ := by change _ = p + 2 * s * (d : ℝ)^2; ring


/-- Realize an affine coordinate ring as a specified open chart of a scheme. -/
def affineChartMapOfRingEquiv {X : Scheme.{u}} {U : X.Opens} {A : Type u}
    [CommRing A] (hU : IsAffineOpen U) (e : A ≃+* Γ(X, U)) :
    Spec (CommRingCat.of A) ⟶ X :=
  Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ hU.fromSpec

instance affineChartMapOfRingEquiv_isOpenImmersion {X : Scheme.{u}} {U : X.Opens}
    {A : Type u} [CommRing A] (hU : IsAffineOpen U) (e : A ≃+* Γ(X, U)) :
    IsOpenImmersion (affineChartMapOfRingEquiv hU e) := by
  unfold affineChartMapOfRingEquiv
  haveI : IsIso (CommRingCat.ofHom e.symm.toRingHom) :=
    Iso.isIso_hom e.symm.toCommRingCatIso
  infer_instance

/-- Compatibility on coefficients makes the affine-chart immersion a
morphism over the base field. -/
theorem affineChartMapOfRingEquiv_toSpec {X : Scheme.{u}} {U : X.Opens} {A k : Type u}
    [CommRing A] [Field k] (f : X ⟶ Spec (CommRingCat.of k))
    (hU : IsAffineOpen U) (e : A ≃+* Γ(X, U)) (s : k →+* A)
    (he : ∀ a : k, e (s a) =
      (f.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a)) :
    affineChartMapOfRingEquiv hU e ≫ f = Spec.map (CommRingCat.ofHom s) := by
  unfold affineChartMapOfRingEquiv
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f
    (isAffineOpen_top _) hU le_top, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  exact (congrArg e.symm (he a)).symm.trans
    (show e.symm (e (s a)) = s a from e.symm_apply_apply (s a))


/-- A Frobenius-fixed plane equation has a prime-field preimage of the same
total degree. The algebra structure is the canonical prime-field map. -/
theorem frobeniusFixed_planePolynomial_preimage (p : ℕ) (hp : p.Prime)
    {K : Type*} [Field K] [CharP K p] :
    letI : Fact p.Prime := ⟨hp⟩
    letI : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
    ∀ (g : MvPolynomial (Fin 2) K), MvPolynomial.map (frobenius K p) g = g →
      ∃ f : MvPolynomial (Fin 2) (ZMod p),
        MvPolynomial.map (algebraMap (ZMod p) K) f = g ∧ f.totalDegree = g.totalDegree := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
  intro g hg
  have hcoeff (m : Fin 2 →₀ ℕ) : (g.coeff m)^p = g.coeff m := by
    have H := congrArg (fun q : MvPolynomial (Fin 2) K => q.coeff m) hg
    simpa only [MvPolynomial.coeff_map, frobenius_def] using H
  obtain ⟨f, hf⟩ := frobenius_fixed_polynomial_descent p hp K g hcoeff
  have hmap : MvPolynomial.map (algebraMap (ZMod p) K) f = g := hf
  refine ⟨f, hmap, ?_⟩
  rw [← hmap]
  simp only [MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective f (algebraMap (ZMod p) K).injective]

/-- Transfer a bound for descended, absolutely irreducible prime-field
equations to a Frobenius-fixed component of the reduced plane curve. -/
theorem componentRationalPoints_le_of_descended_weil_bound (p : ℕ) (hp : p.Prime)
    {K : Type*} [Field K] [CharP K p] :
    letI : Fact p.Prime := ⟨hp⟩
    letI : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
    ∀ (g : MvPolynomial (Fin 2) K), Irreducible g →
      MvPolynomial.map (frobenius K p) g = g → g.totalDegree < p →
      (∀ f : MvPolynomial (Fin 2) (ZMod p),
        Irreducible (MvPolynomial.map (algebraMap (ZMod p) K) f) → f.totalDegree < p →
        ((componentRationalPoints p (MvPolynomial.map (algebraMap (ZMod p) K) f)).card : ℝ) ≤
          p + 2 * Real.sqrt p * (f.totalDegree : ℝ)^2) →
      ((componentRationalPoints p g).card : ℝ) ≤ p + 2 * Real.sqrt p * (g.totalDegree : ℝ)^2 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) K := (ZMod.castHom dvd_rfl K).toAlgebra
  intro g hg hfix hdeg hWeil
  obtain ⟨f, hmap, hd⟩ := frobeniusFixed_planePolynomial_preimage p hp g hfix
  have hir : Irreducible (MvPolynomial.map (algebraMap (ZMod p) K) f) := by
    rwa [hmap]
  have hfd : f.totalDegree < p := by rwa [hd]
  simpa only [hmap, hd] using hWeil f hir hfd

end Hilbert326.Revised
