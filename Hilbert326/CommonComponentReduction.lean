module

public import Hilbert326.IntegralResidueLift
public import Hilbert326.ComponentLeadingReduction

/-! Reduce the actual characteristic-zero factorization in one common residue
field. The common map is constructed, and factorization is preserved without
assuming absolute irreducibility of the reductions. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial Finset
open scoped NumberField

/-- Actual scaled factor coefficients in the common algebraic integer ring. -/
def ambientScaledComponent (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F)) :
    MvPolynomial (Fin 2) (𝓞 (AlgebraicClosure ℚ)) :=
  MvPolynomial.map
    (NumberField.RingOfIntegers.mapRingHom (componentCoefficientField (k := ℚ) g).subtype)
    (integralScaledPolynomial (componentCoefficientField (k := ℚ) g)
      (coefficientFieldPolynomial (k := ℚ) g) (MonomialOrder.lex.leadingCoeff F)
      (actual_component_coefficientField_integral MonomialOrder.lex F hF g hg))

/-- Inclusion in the actual algebraic closure is exactly the actual scalar times factor. -/
theorem ambientScaledComponent_map (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F)) :
    MvPolynomial.map (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
      (ambientScaledComponent F hF g hg) =
      MvPolynomial.C ((MonomialOrder.lex.leadingCoeff F : ℤ) : AlgebraicClosure ℚ)*g := by
  let L := componentCoefficientField (k := ℚ) g
  let q := coefficientFieldPolynomial (k := ℚ) g
  let hint := actual_component_coefficientField_integral MonomialOrder.lex F hF g hg
  have he : (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ)).comp
      (NumberField.RingOfIntegers.mapRingHom L.subtype) =
      L.subtype.comp (algebraMap (𝓞 L) L) := by ext x; rfl
  rw [ambientScaledComponent, MvPolynomial.map_map, he, ← MvPolynomial.map_map]
  change MvPolynomial.map L.subtype
    (MvPolynomial.map (algebraMap (𝓞 L) L)
      (integralScaledPolynomial L q (MonomialOrder.lex.leadingCoeff F) hint)) = _
  rw [integralScaledPolynomial_map L q (MonomialOrder.lex.leadingCoeff F) hint]
  rw [map_mul, MvPolynomial.map_C]
  have hc : L.subtype ((MonomialOrder.lex.leadingCoeff F : ℤ) : L) =
      ((MonomialOrder.lex.leadingCoeff F : ℤ) : AlgebraicClosure ℚ) :=
    map_intCast (show L →+* AlgebraicClosure ℚ from L.subtype) _
  rw [hc]
  change _ * MvPolynomial.map (componentCoefficientField (k := ℚ) g).subtype
    (coefficientFieldPolynomial (k := ℚ) g) = _
  rw [coefficientFieldPolynomial_map (k := ℚ) g]

/-- Common reduction agrees exactly with the actual factor's restricted residue map. -/
theorem ambientScaledComponent_residue (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F))
    (k : Type*) [Field k] (ρ : 𝓞 (AlgebraicClosure ℚ) →+* k) :
    MvPolynomial.C ((MonomialOrder.lex.leadingCoeff F : ℤ) : k)⁻¹ *
        MvPolynomial.map ρ (ambientScaledComponent F hF g hg) =
      actualComponentResiduePolynomial F hF g hg k
        (ρ.comp (NumberField.RingOfIntegers.mapRingHom
          (componentCoefficientField (k := ℚ) g).subtype)) := by
  rw [ambientScaledComponent, MvPolynomial.map_map]
  rfl

/-- An integral factorization with common scalar retains its exact normalized
factorization after every reduction in which the scalar is nonzero. -/
theorem scaled_integral_factorization_reduces {ι A B k : Type*} [Fintype ι]
    [CommRing A] [CommRing B] [Field k]
    (φ : A →+* B) (hφ : Function.Injective φ) (a : ℤ)
    (F : MvPolynomial (Fin 2) ℤ) (G : ι → MvPolynomial (Fin 2) B)
    (U : ι → MvPolynomial (Fin 2) A)
    (hU : ∀ i, MvPolynomial.map φ (U i) = MvPolynomial.C (a : B)*G i)
    (hprod : MvPolynomial.map (Int.castRingHom B) F = MvPolynomial.C (a : B)*∏ i, G i)
    (ρ : A →+* k) (ha : (a : k) ≠ 0) :
    MvPolynomial.map (Int.castRingHom k) F =
      MvPolynomial.C (a : k) * ∏ i, (MvPolynomial.C (a : k)⁻¹ * MvPolynomial.map ρ (U i)) := by
  classical
  have H : MvPolynomial.C (a : A) * ∏ i, U i =
      MvPolynomial.C (a : A) ^ Fintype.card ι * MvPolynomial.map (Int.castRingHom A) F := by
    apply MvPolynomial.map_injective φ hφ
    simp only [map_mul, map_prod, map_pow, MvPolynomial.map_map]
    simp only [MvPolynomial.map_C]
    change MvPolynomial.C (φ (a : A)) * ∏ i, MvPolynomial.map φ (U i) =
      MvPolynomial.C (φ (a : A)) ^ Fintype.card ι *
        MvPolynomial.map (φ.comp (Int.castRingHom A)) F
    rw [map_intCast]
    have hc : φ.comp (Int.castRingHom A) = Int.castRingHom B := Subsingleton.elim _ _
    rw [hc, hprod]
    simp_rw [hU]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    ring
  have R := congrArg (MvPolynomial.map ρ) H
  simp only [map_mul, map_prod, map_pow, MvPolynomial.map_map] at R
  simp only [MvPolynomial.map_C] at R
  change MvPolynomial.C (ρ (a : A)) * ∏ i, MvPolynomial.map ρ (U i) =
    MvPolynomial.C (ρ (a : A)) ^ Fintype.card ι *
      MvPolynomial.map (ρ.comp (Int.castRingHom A)) F at R
  rw [map_intCast] at R
  have hc : ρ.comp (Int.castRingHom A) = Int.castRingHom k := Subsingleton.elim _ _
  rw [hc] at R
  have hn : (MvPolynomial.C (a : k) : MvPolynomial (Fin 2) k) ≠ 0 :=
    fun h => ha (MvPolynomial.C_injective (Fin 2) k (h.trans (map_zero MvPolynomial.C).symm))
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hpow : MvPolynomial.C (a : k) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ hn
  apply mul_left_cancel₀ hpow
  calc
    _ = MvPolynomial.C (a : k) * ∏ i, MvPolynomial.map ρ (U i) := R.symm
    _ = _ := by
      have hi : (MvPolynomial.C (a : k) : MvPolynomial (Fin 2) k) ^ Fintype.card ι *
          MvPolynomial.C (a : k)⁻¹ ^ Fintype.card ι = 1 := by
        rw [← mul_pow, ← map_mul, mul_inv_cancel₀ ha, map_one, one_pow]
      calc
        _ = MvPolynomial.C (a : k) * 1 * ∏ i, MvPolynomial.map ρ (U i) := by ring
        _ = MvPolynomial.C (a : k) *
            (MvPolynomial.C (a : k) ^ Fintype.card ι * MvPolynomial.C (a : k)⁻¹ ^ Fintype.card ι) *
            ∏ i, MvPolynomial.map ρ (U i) := by rw [hi]
        _ = _ := by ring

/-- The actual finite normalized absolute factor set, with no repeated factors. -/
def actualComponentFinset (F : Hilbert326.Bivariate) (hF : F ≠ 0) :
    Finset (MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) :=
  (finite_normalizedComponentSet MonomialOrder.lex
    (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F) (by
      intro hz
      exact hF (MvPolynomial.map_injective (Int.castRingHom (AlgebraicClosure ℚ))
        Int.cast_injective (by simpa using hz)))).toFinset

@[simp] theorem mem_actualComponentFinset (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) :
    g ∈ actualComponentFinset F hF ↔ g ∈ normalizedComponentSet MonomialOrder.lex
      (MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F) :=
  Set.Finite.mem_toFinset _

/-- Rational irreducibility produces the actual multiplicity-free absolute
factorization, rather than adding that factorization as a premise. -/
theorem actualComponentFinset_factorization (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) F)) :
    MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F =
      MvPolynomial.C ((MonomialOrder.lex.leadingCoeff F : ℤ) : AlgebraicClosure ℚ) *
        ∏ g ∈ actualComponentFinset F hF, g := by
  let Q := MvPolynomial.map (Int.castRingHom ℚ) F
  have he : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) Q =
      MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F := by
    rw [MvPolynomial.map_map]
    congr 1
  have H := normalizedComponentSet_factorization (K := AlgebraicClosure ℚ) MonomialOrder.lex Q hir
  dsimp only at H
  simp only [he] at H
  rw [monomialLeadingCoeff_map MonomialOrder.lex (Int.castRingHom (AlgebraicClosure ℚ))
    Int.cast_injective F] at H
  exact H

/-- Every common residue map preserves the entire actual absolute-factor
product, even before the general Noether criterion is proved. -/
theorem actualComponentFinset_common_reduction (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) F))
    (k : Type*) [Field k] (ρ : 𝓞 (AlgebraicClosure ℚ) →+* k)
    (ha : ((MonomialOrder.lex.leadingCoeff F : ℤ) : k) ≠ 0) :
    MvPolynomial.map (Int.castRingHom k) F =
      MvPolynomial.C ((MonomialOrder.lex.leadingCoeff F : ℤ) : k) *
        ∏ g : actualComponentFinset F hF,
          actualComponentResiduePolynomial F hF g.val
            ((mem_actualComponentFinset F hF g.val).mp g.prop) k
            (ρ.comp (NumberField.RingOfIntegers.mapRingHom
              (componentCoefficientField (k := ℚ) g.val).subtype)) := by
  classical
  let S := actualComponentFinset F hF
  let G (g : S) := g.val
  let U (g : S) := ambientScaledComponent F hF g.val
    ((mem_actualComponentFinset F hF g.val).mp g.prop)
  have hprod : MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F =
      MvPolynomial.C ((MonomialOrder.lex.leadingCoeff F : ℤ) : AlgebraicClosure ℚ) * ∏ g : S, G g := by
    rw [Finset.prod_coe_sort S (fun g => g)]
    exact actualComponentFinset_factorization F hF hir
  have H := scaled_integral_factorization_reduces
    (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
    NumberField.RingOfIntegers.coe_injective (MonomialOrder.lex.leadingCoeff F) F G U
    (fun g => ambientScaledComponent_map F hF g.val
      ((mem_actualComponentFinset F hF g.val).mp g.prop)) hprod ρ ha
  simpa only [U, ambientScaledComponent_residue] using H

/-- From only the original generic irreducibility hypotheses, the primitive
curve's entire actual absolute-factor product survives each common reduction. -/
theorem primitiveCurve_common_reduction (P : Hilbert326.Bivariate)
    (hY : 0 < Hilbert326.yDegree P) (hi : Irreducible (Hilbert326.genericFiber P))
    (k : Type*) [Field k] (ρ : 𝓞 (AlgebraicClosure ℚ) →+* k)
    (ha : ((MonomialOrder.lex.leadingCoeff (primitiveFiber P) : ℤ) : k) ≠ 0) :
    let F := primitiveFiber P
    let hF := (primitiveFiber_irreducible_int P hi).ne_zero
    MvPolynomial.map (Int.castRingHom k) F =
      MvPolynomial.C ((MonomialOrder.lex.leadingCoeff F : ℤ) : k) *
        ∏ g : actualComponentFinset F hF,
          actualComponentResiduePolynomial F hF g.val
            ((mem_actualComponentFinset F hF g.val).mp g.prop) k
            (ρ.comp (NumberField.RingOfIntegers.mapRingHom
              (componentCoefficientField (k := ℚ) g.val).subtype)) :=
  actualComponentFinset_common_reduction (primitiveFiber P)
    (primitiveFiber_irreducible_int P hi).ne_zero (primitiveFiber_irreducible_rat P hY hi) k ρ ha

/-- The true coefficient-field embeddings parametrize the entire actual
finite absolute-factor set of the original integral curve. -/
theorem actualComponentFinset_embeddings_bijective (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) F))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ))
    (hg : g ∈ actualComponentFinset F hF) :
    Function.Bijective (fun σ : componentCoefficientField (k := ℚ) g →ₐ[ℚ] AlgebraicClosure ℚ =>
      (⟨MvPolynomial.map σ.toRingHom (coefficientFieldPolynomial (k := ℚ) g),
        (mem_actualComponentFinset F hF _).mpr
          (by
            let Q := MvPolynomial.map (Int.castRingHom ℚ) F
            have he : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) Q =
                MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F := by
              rw [MvPolynomial.map_map]; congr 1
            have hgr := (mem_actualComponentFinset F hF g).mp hg
            have H := coefficientConjugates_subset_components MonomialOrder.lex Q g (he.symm ▸ hgr)
              (component_embedding_is_conjugate g σ)
            exact he ▸ H)⟩ : actualComponentFinset F hF)) := by
  classical
  let Q := MvPolynomial.map (Int.castRingHom ℚ) F
  have he : MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) Q =
      MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F := by
    rw [MvPolynomial.map_map]; congr 1
  constructor
  · intro σ τ H
    exact component_embeddings_injective g (congrArg Subtype.val H)
  · intro h
    obtain ⟨σ, hσ⟩ := (component_embeddings_bijective MonomialOrder.lex Q hir g
      (he.symm ▸ (mem_actualComponentFinset F hF g).mp hg)).2
      ⟨h.val, he.symm ▸ (mem_actualComponentFinset F hF h.val).mp h.prop⟩
    have hv : MvPolynomial.map σ.toRingHom (coefficientFieldPolynomial (k := ℚ) g) = h.val :=
      congrArg (fun z : normalizedComponentSet MonomialOrder.lex
        (MvPolynomial.map (algebraMap ℚ (AlgebraicClosure ℚ)) Q) => z.val) hσ
    exact ⟨σ, Subtype.ext hv⟩

/-- Produce the full absolute-factor product using the embeddings of one
actual coefficient field. The other component fields are not separate inputs. -/
theorem actualComponentFinset_embedding_factorization (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) F))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) (hg : g ∈ actualComponentFinset F hF) :
    MvPolynomial.map (Int.castRingHom (AlgebraicClosure ℚ)) F =
      MvPolynomial.C ((MonomialOrder.lex.leadingCoeff F : ℤ) : AlgebraicClosure ℚ) *
        ∏ σ : componentCoefficientField (k := ℚ) g →ₐ[ℚ] AlgebraicClosure ℚ,
          MvPolynomial.map σ.toRingHom (coefficientFieldPolynomial (k := ℚ) g) := by
  classical
  let B := actualComponentFinset_embeddings_bijective F hF hir g hg
  let e := Equiv.ofBijective _ B
  have H := Fintype.prod_equiv e
    (fun σ => MvPolynomial.map σ.toRingHom (coefficientFieldPolynomial (k := ℚ) g))
    (fun h : actualComponentFinset F hF => h.val) (fun _ => rfl)
  rw [H, Finset.prod_coe_sort (actualComponentFinset F hF) (fun h => h)]
  exact actualComponentFinset_factorization F hF hir

set_option maxHeartbeats 800000 in
/-- The actual one-coefficient-field factor product is preserved by every
common residue map. The characteristic-zero product is supplied internally. -/
theorem actualComponentFinset_embedding_reduction (F : Hilbert326.Bivariate) (hF : F ≠ 0)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom ℚ) F))
    (g : MvPolynomial (Fin 2) (AlgebraicClosure ℚ)) (hg : g ∈ actualComponentFinset F hF)
    (k : Type*) [Field k] (ρ : 𝓞 (AlgebraicClosure ℚ) →+* k)
    (ha : ((MonomialOrder.lex.leadingCoeff F : ℤ) : k) ≠ 0) :
    let L := componentCoefficientField (k := ℚ) g
    let q := coefficientFieldPolynomial (k := ℚ) g
    let hint := actual_component_coefficientField_integral MonomialOrder.lex F hF g
      ((mem_actualComponentFinset F hF g).mp hg)
    MvPolynomial.map (Int.castRingHom k) F =
      MvPolynomial.C ((MonomialOrder.lex.leadingCoeff F : ℤ) : k) *
        ∏ σ : L →ₐ[ℚ] AlgebraicClosure ℚ,
          componentResiduePolynomial L q (MonomialOrder.lex.leadingCoeff F) hint k
            (ρ.comp (NumberField.RingOfIntegers.mapRingHom σ.toRingHom)) := by
  classical
  let L := componentCoefficientField (k := ℚ) g
  let q := coefficientFieldPolynomial (k := ℚ) g
  let a := MonomialOrder.lex.leadingCoeff F
  let hint := actual_component_coefficientField_integral MonomialOrder.lex F hF g
    ((mem_actualComponentFinset F hF g).mp hg)
  let U (σ : L →ₐ[ℚ] AlgebraicClosure ℚ) :=
    MvPolynomial.map (NumberField.RingOfIntegers.mapRingHom σ.toRingHom)
      (integralScaledPolynomial L q a hint)
  have hU (σ : L →ₐ[ℚ] AlgebraicClosure ℚ) :
      MvPolynomial.map (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ)) (U σ) =
        MvPolynomial.C (a : AlgebraicClosure ℚ)*MvPolynomial.map σ.toRingHom q := by
    have he : (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ)).comp
        (NumberField.RingOfIntegers.mapRingHom σ.toRingHom) =
        σ.toRingHom.comp (algebraMap (𝓞 L) L) := by ext x; rfl
    dsimp only [U]
    rw [MvPolynomial.map_map, he, ← MvPolynomial.map_map,
      integralScaledPolynomial_map L q a hint, map_mul, MvPolynomial.map_C]
    rw [map_intCast σ.toRingHom]
  have H := scaled_integral_factorization_reduces
    (algebraMap (𝓞 (AlgebraicClosure ℚ)) (AlgebraicClosure ℚ))
    NumberField.RingOfIntegers.coe_injective a F (fun σ => MvPolynomial.map σ.toRingHom q) U
    hU (actualComponentFinset_embedding_factorization F hF hir g hg) ρ ha
  simp only [U, MvPolynomial.map_map] at H
  exact H

end Hilbert326.Revised
