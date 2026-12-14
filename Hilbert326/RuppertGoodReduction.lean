module

public import Hilbert326.RuppertFormHeight
public import Hilbert326.FormNormReduction

/-! Quantitative good reduction through the norm of an actual integral
Ruppert certificate. -/

public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial
open scoped NumberField

private theorem ruppert_eval_map {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (b : IntegralRuppertCertificate d) (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    φ (b.form.eval₂ (Int.castRingHom R) (fun t => F.coeff t.val)) =
      b.form.eval₂ (Int.castRingHom S) (fun t => (F.map φ).coeff t.val) := by
  rw [eval₂_comp_left, show φ.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]
  simp only [coeff_map]
  rfl

private theorem ruppert_map_degree_le {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    (F.map φ).totalDegree ≤ F.totalDegree :=
  Finset.sup_mono (support_map_subset φ F)

private theorem ruppert_map_degree_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : Function.Injective φ) (F : MvPolynomial (Fin 2) R) :
    (F.map φ).totalDegree = F.totalDegree := by
  simp only [MvPolynomial.totalDegree, support_map_of_injective F hφ]

/-- If a degree-d integral polynomial is absolutely irreducible in
characteristic zero, the norm of a nonvanishing integral certificate
controls absolute irreducibility of every residue polynomial. -/
theorem exists_ruppert_norm_certificate (K : Type) [Field K] [NumberField K]
    (E : Type*) [Field E] [IsAlgClosed E] [Algebra K E]
    (F : MvPolynomial (Fin 2) (𝓞 K)) (d : ℕ) (hd : 0 < d) (hF : F.totalDegree = d)
    (hI : Irreducible (F.map ((algebraMap K E).comp (algebraMap (𝓞 K) K))))
    (M : ℝ) (hM : 1 ≤ M) (hdM : (d : ℝ) ≤ M)
    (hcoeff : ∀ (σ : K →ₐ[ℚ] ℂ) (s : Fin 2 →₀ ℕ),
      ‖σ (algebraMap (𝓞 K) K (F.coeff s))‖ ≤ Real.exp (6*M)) :
    ∃ N : ℤ, N ≠ 0 ∧ Real.log |(N : ℝ)| ≤ 30 * (Module.finrank ℚ K : ℝ) * (d : ℝ)^2 * M ∧
      ∀ (p : ℕ), ¬ (p : ℤ) ∣ N →
        ∀ (l : Type*) [Field l] [CharP l p] (ρ : 𝓞 K →+* l),
          (F.map ρ).totalDegree = d ∧
            ∀ (L : Type*) [Field L] [Algebra l L],
              Irreducible ((F.map ρ).map (algebraMap l L)) := by
  letI : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  let φ := (algebraMap K E).comp (algebraMap (𝓞 K) K)
  have hφ : Function.Injective φ :=
    (algebraMap K E).injective.comp NumberField.RingOfIntegers.coe_injective
  have hFE := (ruppert_map_degree_of_injective φ hφ F).trans hF
  obtain ⟨b, hb⟩ := exists_integralRuppertCertificate (F.map φ) hI d hd hFE
  let η : 𝓞 K := b.form.eval₂ (Int.castRingHom (𝓞 K)) (fun t => F.coeff t.val)
  have hη : η ≠ 0 := by
    intro hz
    apply hb
    rw [← ruppert_eval_map b φ F]
    change φ η = 0
    rw [hz, map_zero]
  let N : ℤ := Algebra.norm ℤ η
  have hN : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr hη
  refine ⟨N, hN, ?_, ?_⟩
  · let B := Real.exp (30*(d : ℝ)^2*M)
    have hηC (σ : K →ₐ[ℚ] ℂ) : ‖σ (η : K)‖ ≤ B := by
      let τ := σ.toRingHom.comp (algebraMap (𝓞 K) K)
      have hτ : Function.Injective τ := σ.injective.comp NumberField.RingOfIntegers.coe_injective
      have hdeg : (F.map τ).totalDegree ≤ d := (ruppert_map_degree_of_injective τ hτ F).trans_le hF.le
      change ‖τ η‖ ≤ B
      change ‖τ (b.form.eval₂ (Int.castRingHom (𝓞 K)) (fun t => F.coeff t.val))‖ ≤ B
      rw [ruppert_eval_map]
      apply b.norm_eval_le_exp (F.map τ) hdeg hd M hM hdM
      intro s
      rw [coeff_map]
      exact hcoeff σ s
    have H := fieldNorm_abs_le_pow K (η : K) B (Real.exp_nonneg _) hηC
    have he : (N : ℚ) = Algebra.norm ℚ (η : K) := Algebra.coe_norm_int η
    have heR : (N : ℝ) = (Algebra.norm ℚ (η : K) : ℝ) := by exact_mod_cast he
    have hbound : |(N : ℝ)| ≤ B^(Module.finrank ℚ K) := by rwa [heR]
    refine (Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hN)) hbound).trans_eq ?_
    rw [Real.log_pow, show B = Real.exp (30*(d : ℝ)^2*M) from rfl, Real.log_exp]
    ring
  · intro p hp l _ _ ρ
    have hρ : ρ η ≠ 0 := fun hz => hp (charP_residue_zero_dvd_fieldNorm K η p l ρ hz)
    have hn : b.form.eval₂ (Int.castRingHom l) (fun t => (F.map ρ).coeff t.val) ≠ 0 := by
      rw [← ruppert_eval_map b ρ F]
      exact hρ
    exact b.absolute_of_eval_ne_zero hd (F.map ρ) ((ruppert_map_degree_le ρ F).trans hF.le) hn

end Hilbert326.Revised
