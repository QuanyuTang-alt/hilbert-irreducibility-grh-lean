module

public import StacksFrontier.Algebra.Module.Projective.Determinant.Basic.RankStrata
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import StacksFrontier.LinearAlgebra.ExteriorPower.MapEquiv

/-!
# The determinant line is invertible

The determinant line of a finite projective module is finite projective, of rank one at every
prime.

## Main results

* `ProjectiveDeterminant.invertible`: the determinant line is finite projective of rank one.
* `ProjectiveDeterminant.rankAtStalk_eq_one`: at every prime the determinant line has rank one.
-/

namespace ProjectiveDeterminant

section

universe u v w

@[expose] public section

open scoped BigOperators

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

section Invertibility

open TensorProduct

variable {P : Type*} [AddCommGroup P] [Module R P]

/-- Submodules on which pairwise orthogonal idempotents act as the identity are independent. -/
private theorem iSupIndep_of_orthogonal_idempotents
    {ι : Type*} {N : Type*} [AddCommGroup N] [Module R N]
    (e : ι → R) (P : ι → Submodule R N)
    (he : Pairwise fun i j => e i * e j = 0)
    (hP : ∀ i x, x ∈ P i → e i • x = x) : iSupIndep P := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  have hsum' := congrArg (fun x : N => e i • x) hsum
  simp only [Finset.smul_sum, smul_zero] at hsum'
  rw [Finset.sum_eq_single i] at hsum'
  · simpa only [hP i (v i) (hv i hi)] using hsum'
  · intro j hj hji
    calc
      e i • v j = e i • (e j • v j) :=
        congrArg (fun x : N => e i • x) (hP j (v j) (hv j hj)).symm
      _ = (e i * e j) • v j := (mul_smul ..).symm
      _ = 0 := by rw [he (Ne.symm hji), zero_smul]
  · intro h
    exact (h hi).elim

/-- The determinant components are independent, since their cutting idempotents are
orthogonal. -/
public theorem component_iSupIndep [Module.Finite R M] [Module.Projective R M] :
    iSupIndep (component (R := R) (M := M)) := by
  apply iSupIndep_of_orthogonal_idempotents
    (fun n => rankIdempotent (R := R) (M := M) n)
  · intro m n hmn
    exact rankIdempotent_mul_eq_zero_of_ne hmn
  · intro n x hx
    exact rankIdempotent_smul_eq_self_of_mem_component hx

/-- The determinant line is finite projective. -/
private theorem module_finite_projective [Module.Finite R M] [Module.Projective R M] :
    Module.Finite R (module (R := R) (M := M)) ∧
      Module.Projective R (module (R := R) (M := M)) := by
  classical
  have hfinite : Module.Finite R (module (R := R) (M := M)) := by
    obtain ⟨s, hs⟩ := exists_finset_rankLocus_cover (R := R) (M := M)
    have : ∀ n : s, Module.Finite R (component (R := R) (M := M) n.val) :=
      fun n => (component_finite_projective n.val).1
    change Module.Finite R (↥(submodule (R := R) (M := M)))
    rw [submodule_eq_iSup_finset_cover hs]
    infer_instance
  have hprojective : Module.Projective R (module (R := R) (M := M)) := by
    let F : (Π₀ n : ℕ, component (R := R) (M := M) n) →ₗ[R]
        ExteriorAlgebra R M :=
      DFinsupp.lsum ℕ (fun n => (component (R := R) (M := M) n).subtype)
    have hF : Function.Injective F :=
      (iSupIndep_iff_dfinsupp_lsum_injective _).mp
        (component_iSupIndep (R := R) (M := M))
    have hrange : F.range = submodule (R := R) (M := M) := by
      simpa only [F, submodule] using
        (Submodule.iSup_eq_range_dfinsupp_lsum
          (component (R := R) (M := M))).symm
    have : ∀ n : ℕ, Module.Projective R (component (R := R) (M := M) n) :=
      fun n => (component_finite_projective n).2
    change Module.Projective R (↥(submodule (R := R) (M := M)))
    rw [← hrange]
    exact Module.Projective.of_equiv' (LinearEquiv.ofInjective F hF)
  exact ⟨hfinite, hprojective⟩

/-- The stalk rank of an exterior power is the binomial coefficient of the stalk rank. -/
@[ega "IV 16.6.5" "Count clause"]
private theorem exteriorPower_rankAtStalk {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (n : ℕ) (p : PrimeSpectrum R) :
    Module.rankAtStalk (⋀[R]^n M) p = (Module.rankAtStalk M p).choose n := by
  let S := p.asIdeal.primeCompl
  let A := Localization.AtPrime p.asIdeal
  let Q := LocalizedModule S M
  let W := ⋀[R]^n M
  let eW : A ⊗[R] W ≃ₗ[A] ⋀[A]^n (A ⊗[R] M) := exteriorPower.baseChangeEquiv R M A n
  let eM : A ⊗[R] M ≃ₗ[A] Q := (LocalizedModule.equivTensorProduct S M).symm
  let eQ : (⋀[A]^n (A ⊗[R] M)) ≃ₗ[A] ⋀[A]^n Q := exteriorPower.mapEquiv eM n
  let e' : LocalizedModule S W ≃ₗ[A] ⋀[A]^n Q :=
    (LocalizedModule.equivTensorProduct S W).trans (eW.trans eQ)
  let : Module.Free A Q := Module.free_of_flat_of_isLocalRing
  have : Module.Finite A Q := inferInstance
  have : Nontrivial A := inferInstance
  change Module.finrank A (LocalizedModule S W) =
    (Module.finrank A Q).choose n
  rw [e'.finrank_eq, exteriorPower.finrank_eq]

private theorem idempotent_localization_eq_zero_of_mem {R : Type*} [CommRing R]
    (e : R) (he : IsIdempotentElem e) (p : PrimeSpectrum R)
    (hp : e ∈ p.asIdeal) :
    (algebraMap R (Localization.AtPrime p.asIdeal)) e = 0 := by
    have hc : (1 - e : R) ∉ p.asIdeal := by
      intro hh
      have h1 : (1 : R) ∈ p.asIdeal := by
        convert p.asIdeal.add_mem hh hp using 1
        ring
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one p.asIdeal).mpr h1)
    have hu : IsUnit ((algebraMap R (Localization.AtPrime p.asIdeal)) (1 - e)) :=
      IsLocalization.map_units (M := p.asIdeal.primeCompl) _
        ⟨1 - e, Ideal.mem_primeCompl_iff.mpr hc⟩
    have hz : e * (1 - e) = 0 := by
      calc
        e * (1 - e) = e - e * e := by ring
        _ = 0 := by rw [he]; ring
    have hza : (algebraMap R (Localization.AtPrime p.asIdeal)) e *
        (algebraMap R (Localization.AtPrime p.asIdeal)) (1 - e) = 0 := by
      rw [← map_mul, hz, map_zero]
    exact hu.mul_right_cancel (by simpa only [zero_mul] using hza)

private theorem idempotent_localization_eq_one_of_not_mem {R : Type*} [CommRing R]
    (e : R) (he : IsIdempotentElem e) (p : PrimeSpectrum R)
    (hp : e ∉ p.asIdeal) :
    (algebraMap R (Localization.AtPrime p.asIdeal)) e = 1 := by
    have hu : IsUnit ((algebraMap R (Localization.AtPrime p.asIdeal)) e) :=
      IsLocalization.map_units (M := p.asIdeal.primeCompl) _
        ⟨e, Ideal.mem_primeCompl_iff.mpr hp⟩
    have ha : IsIdempotentElem ((algebraMap R (Localization.AtPrime p.asIdeal)) e) := by
      change _ * _ = _
      rw [← map_mul, he]
    exact (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp ha

private theorem localizedModule_map_comp {R : Type*} [CommRing R]
    {S : Submonoid R} {N₁ N₂ N₃ : Type*}
    [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂]
    [AddCommGroup N₃] [Module R N₃]
    (f : N₁ →ₗ[R] N₂) (g : N₂ →ₗ[R] N₃) :
    (LocalizedModule.map S g).comp (LocalizedModule.map S f) =
      LocalizedModule.map S (g.comp f) := by
  ext x
  induction x using LocalizedModule.induction_on with
  | h m s => simp [LocalizedModule.map_mk]

private theorem localizedModule_map_smul_id {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] (S : Submonoid R) (e : R) :
    LocalizedModule.map S (e • (LinearMap.id : N →ₗ[R] N)) =
      (algebraMap R (Localization S)) e •
        (LinearMap.id : LocalizedModule S N →ₗ[Localization S] LocalizedModule S N) := by
  rw [map_smul, LocalizedModule.map_id]
  ext x
  simp [algebraMap_smul]

private theorem rankAtStalk_range_smul_id_of_not_mem {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] (e : R) (he : IsIdempotentElem e)
    (p : PrimeSpectrum R) (hp : e ∉ p.asIdeal) :
    Module.rankAtStalk (LinearMap.range (e • (LinearMap.id : N →ₗ[R] N))) p =
      Module.rankAtStalk N p := by
  let S := p.asIdeal.primeCompl
  let A := Localization.AtPrime p.asIdeal
  let f : N →ₗ[R] N := e • LinearMap.id
  let P := LinearMap.range f
  let q : N →ₗ[R] P := f.codRestrict P (fun x => ⟨x, rfl⟩)
  let i : P →ₗ[R] N := P.subtype
  let iq := LocalizedModule.map S i
  let qi := LocalizedModule.map S q
  have hi : Function.Injective iq :=
    LocalizedModule.map_injective S i (Submodule.subtype_injective P)
  have hcomp : iq.comp qi = LinearMap.id := by
    rw [localizedModule_map_comp q i]
    have hfi : i.comp q = f := rfl
    rw [hfi]
    change LocalizedModule.map S (e • LinearMap.id) = _
    rw [localizedModule_map_smul_id S e, idempotent_localization_eq_one_of_not_mem e he p hp]
    simp
  have hs : Function.Surjective iq := fun x => ⟨qi x, LinearMap.congr_fun hcomp x⟩
  let eqv : LocalizedModule S P ≃ₗ[A] LocalizedModule S N :=
    LinearEquiv.ofBijective iq ⟨hi, hs⟩
  exact eqv.finrank_eq

private theorem rankAtStalk_range_smul_id_of_mem {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] (e : R) (he : IsIdempotentElem e)
    (p : PrimeSpectrum R) (hp : e ∈ p.asIdeal) :
    Module.rankAtStalk (LinearMap.range (e • (LinearMap.id : N →ₗ[R] N))) p = 0 := by
  let S := p.asIdeal.primeCompl
  let A := Localization.AtPrime p.asIdeal
  let f : N →ₗ[R] N := e • LinearMap.id
  let P := LinearMap.range f
  let i : P →ₗ[R] N := P.subtype
  let iq := LocalizedModule.map S i
  have hi : Function.Injective iq :=
    LocalizedModule.map_injective S i (Submodule.subtype_injective P)
  have hfix : f.comp i = i := by
    ext x
    rcases x.property with ⟨y, hy⟩
    change e • x.val = x.val
    rw [← hy]
    change e • (e • y) = e • y
    rw [← mul_smul, he]
  have hcomp : (LocalizedModule.map S f).comp iq = iq := by
    rw [localizedModule_map_comp i f, hfix]
  have hz : LocalizedModule.map S f = 0 := by
    change LocalizedModule.map S (e • LinearMap.id) = 0
    rw [localizedModule_map_smul_id S e, idempotent_localization_eq_zero_of_mem e he p hp]
    simp
  have hzero (x : LocalizedModule S P) : iq x = 0 := by
    have hh := LinearMap.congr_fun hcomp x
    rw [hz] at hh
    simpa using hh.symm
  have hsub : Subsingleton (LocalizedModule S P) := by
    constructor
    intro x y
    apply hi
    rw [hzero x, hzero y]
  change Module.finrank A (LocalizedModule S P) = 0
  exact Module.finrank_zero_of_subsingleton

/-- A determinant rank component is the range of its idempotent on the
corresponding exterior power. -/
private noncomputable def componentEquivRange {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (n : ℕ) :
    LinearMap.range ((ProjectiveDeterminant.rankIdempotent (R := R) (M := M) n) •
      (LinearMap.id : (⋀[R]^n M) →ₗ[R] (⋀[R]^n M))) ≃ₗ[R]
      ProjectiveDeterminant.component (R := R) (M := M) n := by
  let W := ⋀[R]^n M
  let e := ProjectiveDeterminant.rankIdempotent (R := R) (M := M) n
  let f : W →ₗ[R] W := e • LinearMap.id
  let P := LinearMap.range f
  let j : W →ₗ[R] ExteriorAlgebra R M := W.subtype
  have hm (x : P) : j x.val ∈ ProjectiveDeterminant.component (R := R) (M := M) n := by
    rcases x.property with ⟨y, hy⟩
    rw [← hy]
    exact Submodule.mem_map.mpr ⟨j y, y.property, by simp [f, j, e]⟩
  let g : P →ₗ[R] ProjectiveDeterminant.component (R := R) (M := M) n :=
    (j.comp P.subtype).codRestrict _ hm
  have hgi : Function.Injective g := by
    intro x y h
    apply Subtype.ext
    apply Submodule.subtype_injective W
    have hv := congrArg Subtype.val h
    exact hv
  have hgs : Function.Surjective g := by
    intro x
    rcases Submodule.mem_map.mp x.property with ⟨z, hz, hx⟩
    let w : W := ⟨z, hz⟩
    refine ⟨⟨f w, ⟨w, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    exact hx
  exact LinearEquiv.ofBijective g ⟨hgi, hgs⟩

/-- A determinant component has stalk rank one on its own stratum and zero elsewhere. -/
private theorem component_rankAtStalk {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (n : ℕ) (p : PrimeSpectrum R) :
    Module.rankAtStalk (ProjectiveDeterminant.component (R := R) (M := M) n) p =
      if Module.rankAtStalk M p = n then 1 else 0 := by
  classical
  let e := ProjectiveDeterminant.rankIdempotent (R := R) (M := M) n
  have he : IsIdempotentElem e :=
    (ProjectiveDeterminant.rankIdempotent_spec (R := R) (M := M) n).1
  have hcongr := congrFun (Module.rankAtStalk_eq_of_equiv
    (R := R)
    (M := ↥(LinearMap.range ((ProjectiveDeterminant.rankIdempotent
      (R := R) (M := M) n) •
        (LinearMap.id : (⋀[R]^n M) →ₗ[R] (⋀[R]^n M)))))
    (N := ProjectiveDeterminant.component (R := R) (M := M) n)
    (componentEquivRange (R := R) (M := M) n)) p
  split_ifs with hp
  · have he' : e ∉ p.asIdeal := by
      have hh : p ∈ ProjectiveDeterminant.rankLocus (R := R) M n := hp
      rw [(ProjectiveDeterminant.rankIdempotent_spec (R := R) (M := M) n).2] at hh
      exact hh
    rw [← hcongr, rankAtStalk_range_smul_id_of_not_mem e he p he', exteriorPower_rankAtStalk, hp,
      Nat.choose_self]
  · have he' : e ∈ p.asIdeal := by
      by_contra hh
      apply hp
      have hh' : p ∈ (PrimeSpectrum.basicOpen
          (ProjectiveDeterminant.rankIdempotent (R := R) (M := M) n) :
            Set (PrimeSpectrum R)) := hh
      rw [← (ProjectiveDeterminant.rankIdempotent_spec (R := R) (M := M) n).2] at hh'
      exact hh'
    rw [← hcongr, rankAtStalk_range_smul_id_of_mem e he p he']

/-- On a finite rank-stratum cover, the determinant module has stalk rank one. -/
private theorem module_rankAtStalk_eq_one_of_finite_cover {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (s : Finset ℕ)
    (hs : ProjectiveDeterminant.submodule (R := R) (M := M) =
      ⨆ n : s, ProjectiveDeterminant.component (R := R) (M := M) n)
    (hcover : (Set.univ : Set (PrimeSpectrum R)) ⊆
      ⋃ n ∈ s, ProjectiveDeterminant.rankLocus (R := R) M n)
    (hf : ∀ n : s,
      Module.Finite R (ProjectiveDeterminant.component (R := R) (M := M) n) ∧
        Module.Projective R (ProjectiveDeterminant.component (R := R) (M := M) n))
    (hi : iSupIndep (fun n : s =>
      (ProjectiveDeterminant.component (R := R) (M := M) n).comap
        (ProjectiveDeterminant.submodule (R := R) (M := M)).subtype))
    (p : PrimeSpectrum R) :
    Module.rankAtStalk (ProjectiveDeterminant.module (R := R) (M := M)) p = 1 := by
  classical
  let D := ProjectiveDeterminant.submodule (R := R) (M := M)
  let C : s → Submodule R D := fun n =>
    (ProjectiveDeterminant.component (R := R) (M := M) n).comap D.subtype
  have htop : (⨆ n : s, C n) = ⊤ := by
    have h' := Submodule.biSup_comap_subtype_eq_top (Set.univ : Set s)
      (fun n : s => ProjectiveDeterminant.component (R := R) (M := M) n)
    have hsup : (⨆ i ∈ (Set.univ : Set s),
        ProjectiveDeterminant.component (R := R) (M := M) i) =
        (⨆ i : s, ProjectiveDeterminant.component (R := R) (M := M) i) := by
      simp
    rw [hsup, ← hs] at h'
    simpa [C, D] using h'
  let eD : (Π₀ n : s, C n) ≃ₗ[R] D := hi.linearEquiv htop
  let eP : ((n : s) → C n) ≃ₗ[R] D := DFinsupp.linearEquivFunOnFintype.symm.trans eD
  let eqv (n : s) : C n ≃ₗ[R] ProjectiveDeterminant.component (R := R) (M := M) n :=
    Submodule.comapSubtypeEquivOfLe (ProjectiveDeterminant.component_le_submodule n)
  have : ∀ n : s, Module.Projective R (C n) := fun n => by
    let : Module.Projective R (ProjectiveDeterminant.component (R := R) (M := M) n) :=
      (hf n).2
    exact Module.Projective.of_equiv' (eqv n).symm
  have : ∀ n : s, Module.Flat R (C n) := fun _ => Module.Flat.of_projective
  have : ∀ n : s, Module.Finite R (C n) := fun n => by
    let : Module.Finite R (ProjectiveDeterminant.component (R := R) (M := M) n) :=
      (hf n).1
    exact Module.Finite.equiv (eqv n).symm
  have hsum := Module.rankAtStalk_pi (fun n : s => C n) p
  have hcongr : Module.rankAtStalk D p = Module.rankAtStalk ((n : s) → C n) p :=
    (congrFun (Module.rankAtStalk_eq_of_equiv (R := R) (M := ((n : s) → C n))
      (N := D) eP) p).symm
  rw [hcongr, hsum]
  let r := Module.rankAtStalk M p
  have hr : r ∈ s := by
    obtain ⟨m, hm, hpm⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ p))
    have hmr : m = r := hpm.symm
    exact hmr ▸ hm
  have hC (n : s) : Module.rankAtStalk (C n) p =
      if r = (n : ℕ) then 1 else 0 := by
    have h := congrFun (Module.rankAtStalk_eq_of_equiv
      (R := R) (M := C n)
      (N := ProjectiveDeterminant.component (R := R) (M := M) n) (eqv n)) p
    simpa only [component_rankAtStalk, r] using h
  simp_rw [hC]
  rw [finsum_eq_sum_of_fintype]
  have huniq : ∀ i j : s, r = (i : ℕ) → r = (j : ℕ) → i = j := by
    intro i j hi hj
    exact Subtype.ext (hi.symm.trans hj)
  rw [Fintype.sum_ite_eq_ite_exists (fun i : s => r = (i : ℕ)) huniq]
  simp [hr]

/-- The determinant line is finite locally free of rank one. -/
public theorem invertible [Module.Finite R M] [Module.Projective R M] :
    Module.Invertible R (module (R := R) (M := M)) := by
  let : Module.Finite R (module (R := R) (M := M)) := module_finite_projective.1
  let : Module.Projective R (module (R := R) (M := M)) := module_finite_projective.2
  obtain ⟨s, hs⟩ := exists_finset_rankLocus_cover (R := R) (M := M)
  have hsub := submodule_eq_iSup_finset_cover hs
  let D := submodule (R := R) (M := M)
  let C : s → Submodule R D := fun n =>
    (component (R := R) (M := M) n).comap D.subtype
  have hind : iSupIndep C := by
    apply iSupIndep_of_orthogonal_idempotents
      (fun n : s => rankIdempotent (R := R) (M := M) n) C
    · intro i j hij
      exact rankIdempotent_mul_eq_zero_of_ne (fun h => hij (Subtype.ext h))
    · intro i x hx
      apply Subtype.ext
      exact rankIdempotent_smul_eq_self_of_mem_component hx
  exact invertible_of_rankAtStalk_eq_one (fun p =>
    module_rankAtStalk_eq_one_of_finite_cover s hsub hs
      (fun n => component_finite_projective n) hind p)

end Invertibility

/-- At every prime the determinant line has rank one. -/
public theorem rankAtStalk_eq_one [Module.Finite R M] [Module.Projective R M]
    (p : PrimeSpectrum R) :
    Module.rankAtStalk (module (R := R) (M := M)) p = 1 := by
  let := invertible (R := R) (M := M)
  exact Module.Invertible.finrank_eq_one _ _

end

end

end ProjectiveDeterminant
