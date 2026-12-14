module

public import Hilbert326.FiberAlgebra
public import Hilbert326.ScaledFiberRoots

/-! The integral monic order inside the actual rational specialization algebra. -/

public noncomputable section

namespace Hilbert326.Revised

open Polynomial

/-- Base change on an integral polynomial quotient, realized by mapping coefficients. -/
def integralQuotientMap (f : ℤ[X]) : AdjoinRoot f →+* fiberAlgebra f := by
  refine AdjoinRoot.lift ((AdjoinRoot.of _).comp (Int.castRingHom ℚ)) (AdjoinRoot.root _) ?_
  rw [← eval₂_map]
  exact AdjoinRoot.eval₂_root _

@[simp] theorem integralQuotientMap_mk (f g : ℤ[X]) :
    integralQuotientMap f (AdjoinRoot.mk f g) = AdjoinRoot.mk _ (g.map (Int.castRingHom ℚ)) := by
  rw [integralQuotientMap, AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← aeval_def, AdjoinRoot.aeval_eq]

/-- A monic order embeds in its rational algebra by compatibility of monic division. -/
theorem integralQuotientMap_injective (f : ℤ[X]) (hf : f.Monic) :
    Function.Injective (integralQuotientMap f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [integralQuotientMap_mk, AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd (hf.map _),
    ← map_modByMonic _ hf] at hx
  apply AdjoinRoot.mk_eq_zero.mpr
  apply (modByMonic_eq_zero_iff_dvd hf).mp
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  simpa only [Polynomial.map_zero] using hx

/-- An equivalence of rational polynomial quotients transports reducedness. -/
theorem integralNormalization_separable {K : Type*} [Field K] [PerfectField K]
    (f : ℤ[X]) (hn : 0 < f.natDegree) (φ : ℤ →+* K) (hb : φ f.leadingCoeff ≠ 0)
    (hs : (f.map φ).Separable) : (f.integralNormalization.map φ).Separable := by
  let g := f.map φ
  let h := f.integralNormalization.map φ
  have hf : f ≠ 0 := by intro he; simp [he] at hn
  letI : IsReduced (AdjoinRoot g) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_iff_span_singleton.mp hs.squarefree.isRadical)
  let e := integralNormalizationAlgEquiv f hn φ hb
  have hR : IsReduced (AdjoinRoot h) := isReduced_of_injective e.symm e.symm.injective
  apply PerfectField.separable_iff_squarefree.mpr
  apply (isRadical_iff_squarefree_of_ne_zero ((monic_integralNormalization hf).map φ).ne_zero).mp
  apply isRadical_iff_span_singleton.mpr
  exact (Ideal.isRadical_iff_quotient_reduced _).mpr hR

/-- Every element of the rational quotient has an integral multiple coming from
its actual integer presentation. -/
theorem integralQuotientMap_clear_denominator (f : ℤ[X]) (x : fiberAlgebra f) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ a : AdjoinRoot f, integralQuotientMap f a = (z : fiberAlgebra f) * x := by
  obtain ⟨P, rfl⟩ := AdjoinRoot.mk_surjective x
  obtain ⟨z, hz, he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  let Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  have hcast : (algebraMap ℤ ℚ) = Int.castRingHom ℚ := Subsingleton.elim _ _
  have he' : Q.map (Int.castRingHom ℚ) = C (z : ℚ) * P := by
    rw [← hcast, he, ← IsScalarTower.algebraMap_smul ℚ z P, smul_eq_C_mul]
    rfl
  refine ⟨z, nonZeroDivisors.ne_zero hz, AdjoinRoot.mk f Q, ?_⟩
  rw [integralQuotientMap_mk, he', map_mul, AdjoinRoot.mk_C]
  congr 1

end Hilbert326.Revised
