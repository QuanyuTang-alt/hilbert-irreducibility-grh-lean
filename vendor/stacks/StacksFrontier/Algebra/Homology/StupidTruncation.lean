module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.HomEquiv
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.Single
public import StacksFrontier.Algebra.Homology.Embedding.StupidTruncHomology

@[expose] public section

/-!
# The inclusion of a brutal truncation, and the tower it generates

Mathlib's `HomologicalComplex.stupidTrunc K e` is the *brutal* (or *stupid*) truncation of a
complex `K` along an embedding of complex shapes `e`: it keeps the terms of `K` in the image of
`e` and replaces the others by zero. When `e` is a truncation embedding onto a final segment
(`e.IsTruncGE`), the terms that were discarded sit in degrees *below* the retained ones, so the
retained differentials assemble into an honest subcomplex, and Mathlib provides the canonical
inclusion `HomologicalComplex.ιStupidTrunc : σ^{≥a}K ⟶ K`, a monomorphism. This file factors maps
through it and assembles the truncations into a tower.

For cochain complexes indexed by `ℤ` the embeddings `ComplexShape.embeddingUpIntGE a` give the
truncations `σ^{≥a}K`, and the inclusions above organise them into an increasing tower whose
successive quotients are single complexes: for every `p` there is a short exact sequence

`0 ⟶ σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ) ⟶ 0`.

That sequence is the induction step behind several arguments — the hyper-Ext spectral sequence
and the K-flatness of a bounded above complex of flat modules among them — so it lives in its
own module rather than being duplicated privately by each consumer.

## Main definitions

* `StacksDraft.StupidTruncation.liftStupidTrunc`: the factorisation of a map out of a complex
  strictly supported on `e` through `K.stupidTrunc e`.
* `StacksDraft.StupidTruncation.stupidTruncTower`: the tower `i ↦ σ^{≥ -i}K`, a functor
  `ℤ ⥤ CochainComplex C ℤ`.
* `StacksDraft.StupidTruncation.stupidTruncGEShortComplex`: the short complex
  `σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ)`.

## Main results

* `StacksDraft.StupidTruncation.stupidTruncGEShortComplex_shortExact`: the short complex above
  is short exact, being degreewise split.

That the inclusion `σ^{≥a}K ⟶ K` is an isomorphism on cohomology above `a` is
`HomologicalComplex.isIso_homologyMap_ιStupidTrunc_embeddingUpIntGE`.
-/

open CategoryTheory CategoryTheory.Limits

namespace StacksDraft.StupidTruncation

universe u v

section Inclusion

open HomologicalComplex ComplexShape

variable {A : Type*} [Category* A] [HasZeroMorphisms A] [HasZeroObject A]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex A c') (e : c.Embedding c')

/-- A map from a complex strictly supported on `e` factors through the corresponding stupid
truncation. -/
noncomputable def liftStupidTrunc [e.IsRelIff]
    {L : HomologicalComplex A c'} [L.IsStrictlySupported e] (f : L ⟶ K) :
    L ⟶ K.stupidTrunc e :=
  e.liftExtend (restrictionMap f e) (fun _ hj i' hij' ↦
    (L.isZero_X_of_isStrictlySupported e i' (hj.notMem hij')).eq_of_src _ _)

/-- In a degree `i' = e.f i` retained by the truncation, the factorisation `liftStupidTrunc` is
the original map followed by the inverse of `stupidTruncXIso`, which identifies the truncation
with `K` in that degree. -/
lemma liftStupidTrunc_f [e.IsRelIff]
    {L : HomologicalComplex A c'} [L.IsStrictlySupported e] (f : L ⟶ K) {i : ι} {i' : ι'}
    (hi : e.f i = i') :
    (liftStupidTrunc K e f).f i' = f.f i' ≫ (K.stupidTruncXIso e hi).inv :=
  (e.liftExtend_f _ _ hi).trans (by
    rw [restrictionMap_f' f e hi]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl)

/-- The factorisation `liftStupidTrunc` is one: composing it with the inclusion returns the
original map. Since the inclusion is a monomorphism, this characterises it. -/
lemma liftStupidTrunc_ι [e.IsTruncGE]
    {L : HomologicalComplex A c'} [L.IsStrictlySupported e] (f : L ⟶ K) :
    liftStupidTrunc K e f ≫ ιStupidTrunc K e = f := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    rw [HomologicalComplex.comp_f, liftStupidTrunc_f K e f hi, ιStupidTrunc_f_eq K e hi,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · exact (L.isZero_X_of_isStrictlySupported e i' (by simpa using hi')).eq_of_src _ _

end Inclusion

section Tower

open HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  (K : CochainComplex C ℤ)

/-- The comparison `σ^{≥b}K ⟶ σ^{≥a}K` for `a ≤ b`: the larger truncation is strictly supported
in degrees `≥ a`, so its inclusion into `K` factors through `σ^{≥a}K`. -/
noncomputable def stupidTruncGEMapLE {a b : ℤ} (h : a ≤ b) :
    K.stupidTrunc (embeddingUpIntGE b) ⟶ K.stupidTrunc (embeddingUpIntGE a) := by
  letI := CochainComplex.isStrictlyGE_of_ge (K.stupidTrunc (embeddingUpIntGE b)) a b h
  exact liftStupidTrunc K (embeddingUpIntGE a) (ιStupidTrunc K (embeddingUpIntGE b))

/-- The comparisons of the tower are compatible with the inclusions into `K`. -/
lemma stupidTruncGEMapLE_ι {a b : ℤ} (h : a ≤ b) :
    stupidTruncGEMapLE K h ≫ ιStupidTrunc K (embeddingUpIntGE a) =
      ιStupidTrunc K (embeddingUpIntGE b) := by
  have := CochainComplex.isStrictlyGE_of_ge (K.stupidTrunc (embeddingUpIntGE b)) a b h
  apply liftStupidTrunc_ι

/-- The increasing tower whose term at `i` retains degrees at least `-i`.

Functoriality is forced: the inclusions into `K` are monomorphisms and, by
`stupidTruncGEMapLE_ι`, every comparison is determined by them. -/
noncomputable def stupidTruncTower : ℤ ⥤ CochainComplex C ℤ where
  obj i := K.stupidTrunc (embeddingUpIntGE (-i))
  map f := stupidTruncGEMapLE K (neg_le_neg (leOfHom f))
  map_id i := by
    apply (cancel_mono (ιStupidTrunc K (embeddingUpIntGE (-i)))).1
    simp only [stupidTruncGEMapLE_ι, Category.id_comp]
  map_comp f g := by
    apply (cancel_mono (ιStupidTrunc K (embeddingUpIntGE _))).1
    simp only [Category.assoc, stupidTruncGEMapLE_ι]

/-- In a retained degree `n ≥ a`, the term `(σ^{≥a}K)ⁿ` is identified with `Kⁿ`. -/
noncomputable abbrev stupidTruncGEXIso (a n : ℤ) (h : a ≤ n) :
    (K.stupidTrunc (embeddingUpIntGE a)).X n ≅ K.X n :=
  K.stupidTruncXIso (embeddingUpIntGE a) (i := (n - a).toNat)
    (by change a + ((n - a).toNat : ℤ) = n; omega)

/-- In a retained degree, the inclusion `σ^{≥a}K ⟶ K` is the identification of terms; in
particular it is an isomorphism there. -/
lemma ιStupidTruncGE_f (a n : ℤ) (h : a ≤ n) :
    (ιStupidTrunc K (embeddingUpIntGE a)).f n = (stupidTruncGEXIso K a n h).hom :=
  ιStupidTrunc_f_eq K _ _

/-- In retained degrees the differential of `σ^{≥a}K` is that of `K`. -/
theorem stupidTruncGE_d_eq (a i j : ℤ) (hi : a ≤ i) (hj : a ≤ j) :
    (K.stupidTrunc (embeddingUpIntGE a)).d i j =
      (stupidTruncGEXIso K a i hi).hom ≫ K.d i j ≫ (stupidTruncGEXIso K a j hj).inv :=
  K.stupidTrunc_d_eq _ _ _

/-- In a degree retained by both truncations, the comparison `σ^{≥b}K ⟶ σ^{≥a}K` is an
isomorphism, namely the composite of the two identifications with `Kⁿ`. -/
lemma stupidTruncGEMapLE_f {a b : ℤ} (h : a ≤ b) (n : ℤ) (hn : b ≤ n) :
    (stupidTruncGEMapLE K h).f n = (stupidTruncGEXIso K b n hn).hom ≫
      (stupidTruncGEXIso K a n (h.trans hn)).inv := by
  apply (cancel_mono (stupidTruncGEXIso K a n (h.trans hn)).hom).1
  have eq := congrArg (fun f => f.f n) (stupidTruncGEMapLE_ι K h)
  simpa only [HomologicalComplex.comp_f, ιStupidTruncGE_f K a n (h.trans hn),
    ιStupidTruncGE_f K b n hn, Category.assoc, Iso.inv_hom_id, Category.comp_id] using eq

/-- The projection of `σ^{≥p}K` onto its bottom term, viewed as a map to the single complex
`(single p).obj (Kᵖ)`. -/
noncomputable def stupidTruncGEπ (p : ℤ) :
    K.stupidTrunc (embeddingUpIntGE p) ⟶ (single C (.up ℤ) p).obj (K.X p) :=
  mkHomToSingle (stupidTruncGEXIso K p p le_rfl).hom (fun i hi ↦
    (CochainComplex.isZero_of_isStrictlyGE (K.stupidTrunc (embeddingUpIntGE p)) p i
      (by change i + 1 = p at hi; omega)).eq_of_src _ _)

/-- The degree-`p` component of the projection to the single complex. -/
lemma stupidTruncGEπ_f (p : ℤ) :
    (stupidTruncGEπ K p).f p = (stupidTruncGEXIso K p p le_rfl).hom ≫
      (singleObjXSelf (.up ℤ) p (K.X p)).inv :=
  mkHomToSingle_f _ _

/-- The short complex `σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ)` exhibiting the bottom term of
a brutal truncation as its quotient by the next truncation. It is short exact; see
`stupidTruncGEShortComplex_shortExact`. -/
noncomputable def stupidTruncGEShortComplex (p : ℤ) :
    ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (stupidTruncGEMapLE K (show p ≤ p + 1 by omega)) (stupidTruncGEπ K p)
    (by
      apply to_single_hom_ext
      exact (CochainComplex.isZero_of_isStrictlyGE (K.stupidTrunc (embeddingUpIntGE (p + 1)))
        (p + 1) p (by omega)).eq_of_src _ _)

end Tower

section ShortExact

open HomologicalComplex ComplexShape

variable {C : Type u} [Category.{v} C] [Abelian C] (K : CochainComplex C ℤ)

/-- The sequence `0 ⟶ σ^{≥p+1}K ⟶ σ^{≥p}K ⟶ (single p).obj (Kᵖ) ⟶ 0` is short exact.

It is checked degreewise, and in each degree it is split: in degree `p` the first term vanishes
and the projection is an isomorphism, while in every other degree the first map is an
isomorphism and the single complex vanishes. -/
lemma stupidTruncGEShortComplex_shortExact (p : ℤ) :
    (stupidTruncGEShortComplex K p).ShortExact := by
  refine shortExact_of_degreewise_shortExact _ fun n => ?_
  let S := (stupidTruncGEShortComplex K p).map (eval C (.up ℤ) n)
  change S.ShortExact
  by_cases hn : n = p
  · subst n
    apply (ShortComplex.Splitting.ofIsZeroOfIsIso S ?_ ?_).shortExact
    · exact K.isZero_X_stupidTrunc_embeddingUpIntGE (p + 1) p (by omega)
    · change IsIso ((stupidTruncGEπ K p).f p)
      rw [stupidTruncGEπ_f]
      infer_instance
  · apply (ShortComplex.Splitting.ofIsIsoOfIsZero S ?_ ?_).shortExact
    · change IsIso ((stupidTruncGEMapLE K (show p ≤ p + 1 by omega)).f n)
      by_cases hpn : p < n
      · rw [stupidTruncGEMapLE_f K _ n (by omega)]
        infer_instance
      · exact IsZero.isIso (K.isZero_X_stupidTrunc_embeddingUpIntGE (p + 1) n (by omega))
          (K.isZero_X_stupidTrunc_embeddingUpIntGE p n (by omega)) _
    · exact isZero_single_obj_X (.up ℤ) p (K.X p) n hn

end ShortExact

end StacksDraft.StupidTruncation
