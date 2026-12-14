module

public import Hilbert326.SincResidues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The logarithmic moment of the actual sinc weight. Decompose the integers
into the `T` residue classes, each of mass one. Each rescaled class has a
uniformly summable majorant, including the factors growing logarithmically. -/

public noncomputable section

namespace Hilbert326.Revised

open scoped Real

private def envelope (n : ℤ) : ℝ := if |(n : ℝ)| ≤ 1 then 4 else
  16 / |(n : ℝ)| ^ (3/2 : ℝ)

private theorem envelope_nonneg (n : ℤ) : 0 ≤ envelope n := by
  unfold envelope
  split <;> positivity

private theorem envelope_summable : Summable envelope := by
  let g : ℤ → ℝ := fun n => 1 / |(n : ℝ)| ^ (3/2 : ℝ)
  have hg : Summable g := (Real.summable_one_div_int_add_rpow 0 (3/2)).2 (by norm_num) |>.congr
    (fun n => by simp [g])
  let s : Set ℤ := Set.Icc (-1) 1
  have hs : s.Finite := Set.finite_Icc _ _
  have hI : Summable (s.indicator fun _ => (4 : ℝ)) :=
    summable_of_ne_finset_zero (s := hs.toFinset) (fun n hn =>
      Set.indicator_of_notMem (by simpa using hn) _)
  refine (hI.add ((hg.mul_left 16).indicator sᶜ)).congr fun n => ?_
  have hiff : n ∈ s ↔ |(n : ℝ)| ≤ 1 := by
    simp only [s, Set.mem_Icc, abs_le]
    exact_mod_cast (Iff.rfl : ((-1 : ℤ) ≤ n ∧ n ≤ 1) ↔ (-1 ≤ n ∧ n ≤ 1))
  by_cases hn : n ∈ s
  · simp [envelope, hn, hiff.mp hn]
  · have hn' := mt hiff.mpr hn
    simp [envelope, hn, hn', g, div_eq_mul_inv]

/-- The two tails are bounded by telescoping inverse square roots. -/
private theorem envelope_tsum_le : (∑' n, envelope n) ≤ 76 := by
  let g (n : ℕ) : ℝ := (Real.sqrt ((n : ℝ)+1))⁻¹
  have hterm (n : ℕ) : envelope ((n : ℤ)+2) ≤ 32*(g n-g (n+1)) := by
    let a := Real.sqrt ((n : ℝ)+1)
    let b := Real.sqrt ((n : ℝ)+2)
    have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
    have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have ha₂ : a^2 = (n : ℝ)+1 := Real.sq_sqrt (by positivity)
    have hb₂ : b^2 = (n : ℝ)+2 := Real.sq_sqrt (by positivity)
    have hdiff : a⁻¹-b⁻¹ = 1/(a*b*(a+b)) := calc
      _ = (b-a)/(a*b) := by field_simp
      _ = _ := by
        apply (div_eq_div_iff (mul_ne_zero ha.ne' hb.ne')
          (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') (add_pos ha hb).ne')).2
        calc
          _ = a*b*(b^2-a^2) := by ring
          _ = _ := by rw [ha₂, hb₂]; ring
    have hprod : a*b*(a+b) ≤ 2*b^3 := calc
      _ ≤ b*b*(b+b) := by gcongr
      _ = _ := by ring
    have hbpow : ((n : ℝ)+2)^(3/2 : ℝ) = b^3 := by
      rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      change ((n : ℝ)+2)*b = b^3
      rw [← hb₂]
      ring
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hcast : |(((n : ℤ)+2 : ℤ) : ℝ)| = (n : ℝ)+2 := by
      push_cast
      exact abs_of_nonneg (by positivity)
    rw [envelope, hcast, if_neg (show ¬ (n : ℝ)+2 ≤ 1 by linarith), hbpow]
    change _ ≤ 32*(a⁻¹-(Real.sqrt (((n+1 : ℕ) : ℝ)+1))⁻¹)
    rw [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ)+1 = 2 by norm_num]
    change _ ≤ 32*(a⁻¹-b⁻¹)
    rw [hdiff]
    calc
      _ = 32/(2*b^3) := by field_simp; ring
      _ ≤ 32/(a*b*(a+b)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod
      _ = _ := by ring
  have hsum : (∑' n : ℕ, envelope ((n : ℤ)+2)) ≤ 32 :=
    Real.tsum_le_of_sum_range_le (fun n => envelope_nonneg _) fun k => calc
      _ ≤ ∑ n ∈ Finset.range k, 32*(g n-g (n+1)) :=
        Finset.sum_le_sum (fun n _ => hterm n)
      _ = 32*(g 0-g k) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ _ := by
        have hg₀ : g 0 = 1 := by norm_num [g]
        have hgk : 0 ≤ g k := by dsimp [g]; positivity
        linarith
  have heven : Function.Even envelope := fun n => by simp [envelope, abs_neg]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven envelope_summable,
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => envelope (n : ℤ))]
  have hinj : Function.Injective (fun n : ℕ => ((n+1 : ℕ) : ℤ)) :=
    Int.ofNat_injective.comp (Nat.succ_injective)
  have hSummable : Summable (fun n : ℕ => envelope ((n+1 : ℕ) : ℤ)) :=
    envelope_summable.comp_injective hinj
  rw [hSummable.tsum_eq_zero_add, two_nsmul]
  have h0 : envelope 0 = 4 := by norm_num [envelope]
  have h1 : envelope (((0+1 : ℕ) : ℤ)) = 4 := by norm_num [envelope]
  have hS : (∑' n : ℕ, envelope (((n+1+1 : ℕ) : ℤ))) ≤ 32 := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℤ)+1 = 2 by norm_num] using hsum
  linarith only [h0, h1, hS]

private theorem sinc_affine_bound (δ : ℝ) (hδ : |δ| ≤ 1/2) (n : ℤ) :
    Real.sinc (π*((n : ℝ)+δ))^2 * Real.log (2+|(n : ℝ)|) ≤ envelope n := by
  let x : ℝ := |(n : ℝ)|
  have hx₀ : 0 ≤ x := abs_nonneg _
  have hlog₀ : 0 ≤ Real.log (2+x) := Real.log_nonneg (by linarith)
  unfold envelope
  change Real.sinc (π*((n : ℝ)+δ))^2 * Real.log (2+x) ≤
    (if x ≤ 1 then 4 else 16 / x ^ (3/2 : ℝ))
  split_ifs with hx
  · have hsq : Real.sinc (π*((n : ℝ)+δ))^2 ≤ 1 := by
      exact (sq_le_one_iff_abs_le_one _).2 (Real.abs_sinc_le_one _)
    exact (mul_le_of_le_one_left hlog₀ hsq).trans (by linarith [Real.log_le_sub_one_of_pos (show 0 < 2+x by linarith)])
  · have hx₁ : 1 < x := lt_of_not_ge hx
    have hxpos : 0 < x := by linarith
    let u := π*((n : ℝ)+δ)
    have hu : x/2 ≤ |u| := by
      have htri := abs_add_le ((n : ℝ)+δ) (-δ)
      rw [add_neg_cancel_right, abs_neg] at htri
      have hlow : x/2 ≤ |(n : ℝ)+δ| := by linarith
      have hpi : 1 ≤ π := by linarith [Real.pi_gt_three]
      exact hlow.trans (by dsimp [u]; rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [abs_nonneg ((n : ℝ)+δ)])
    have hu₀ : 0 < |u| := lt_of_lt_of_le (by positivity) hu
    have hu' : u ≠ 0 := abs_pos.mp hu₀
    have hsq : Real.sinc u ^ 2 ≤ (2/x)^2 := by
      apply sq_le_sq.2
      rw [abs_of_pos (show 0 < 2/x by positivity), Real.sinc_of_ne_zero hu', abs_div]
      apply (div_le_div_iff₀ hu₀ hxpos).2
      have hsin := Real.abs_sin_le_one u
      nlinarith [mul_le_mul_of_nonneg_right hsin hx₀]
    have hl : Real.log (2+x) ≤ 4 * x ^ (1/2 : ℝ) := by
      have h := Real.log_le_rpow_div (x := 2+x) (ε := 1/2) (by positivity) (by norm_num)
      have hmono := Real.rpow_le_rpow (show 0 ≤ 2+x by positivity) (show 2+x ≤ 4*x by linarith)
        (show (0:ℝ) ≤ 1/2 by norm_num)
      have h4 : (4 : ℝ) ^ (1/2 : ℝ) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hx₀, h4] at hmono
      linarith
    calc
      _ ≤ (2/x)^2 * (4 * x ^ (1/2 : ℝ)) := mul_le_mul hsq hl hlog₀ (sq_nonneg _)
      _ = 16 / x ^ (3/2 : ℝ) := by
        rw [show (3/2:ℝ) = 2-1/2 by norm_num, Real.rpow_sub hxpos, Real.rpow_two]
        have hh : x ^ (1/2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
        field_simp
        <;> ring

private theorem logMoment_residue (T : ℕ) (hT : 1 ≤ T) (b : ZMod T) :
    Summable (fun t : {t : ℤ // (t : ZMod T) = b} =>
      sincWeight T t * Real.log (2+|(t.val : ℝ)|)) ∧
    (∑' t : {t : ℤ // (t : ZMod T) = b}, sincWeight T t * Real.log (2+|(t.val : ℝ)|)) ≤
      Real.log (2*T) + ∑' n, envelope n := by
  have hTn : T ≠ 0 := by omega
  haveI : NeZero T := ⟨hTn⟩
  have hT₁ : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hT₀ : (0:ℝ) < T := by linarith
  let a := b.val
  have ha : a < T := ZMod.val_lt b
  have ha' : ((a : ℤ) : ZMod T) = b := by simp [a, ZMod.natCast_zmod_val]
  rw [← ha']
  let e := residueEquiv T hTn (a : ℤ)
  let w (n : ℤ) := sincWeight T (e n).val
  let f (t : {t : ℤ // (t : ZMod T) = ((a : ℤ) : ZMod T)}) :=
    sincWeight T t * Real.log (2+|(t.val : ℝ)|)
  let δ := (a : ℝ) / T - 1/2
  have ha₁ : (a:ℝ) ≤ T := by exact_mod_cast ha.le
  have ha₀ : 0 ≤ (a:ℝ) := by positivity
  have hδ : |δ| ≤ 1/2 := by
    apply abs_le.2
    have huv : (a:ℝ) / T ≤ 1 := (div_le_one hT₀).mpr ha₁
    have huv₀ : 0 ≤ (a:ℝ) / T := by positivity
    exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  have hw (n : ℤ) : w n = Real.sinc (π*((n : ℝ)+δ))^2 := by
    change sincWeight T ((a : ℤ) + (T : ℤ)*n) = _
    unfold sincWeight δ
    push_cast
    congr 2
    field_simp
    ring
  have hm := (hasSum_sincWeight_residue T T hTn le_rfl (((a : ℤ) : ZMod T)))
  rw [div_self hT₀.ne'] at hm
  have hwS : HasSum w 1 := e.hasSum_iff.mpr hm
  have hle (n : ℤ) : f (e n) ≤ w n * Real.log (2*T) + envelope n := by
    have habs : |((a : ℝ) + (T : ℝ)*(n : ℝ))| ≤ T + T * |(n : ℝ)| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg ha₀, abs_mul, abs_of_pos hT₀]
      linarith
    have harg : 2 + |((a : ℝ) + (T : ℝ)*(n : ℝ))| ≤ (2*T)*(2+|(n : ℝ)|) := by
      nlinarith [mul_nonneg hT₀.le (abs_nonneg (n : ℝ))]
    have hl := Real.log_le_log (by positivity : 0 < 2+|((a : ℝ) + (T : ℝ)*(n : ℝ))|) harg
    rw [Real.log_mul (by positivity : (2*(T : ℝ)) ≠ 0) (by positivity : 2+|(n : ℝ)| ≠ 0)] at hl
    have hnon := sincWeight_nonneg T (e n).val
    have hh := mul_le_mul_of_nonneg_left hl hnon
    change sincWeight T (e n).val * Real.log (2+|(((a : ℤ) + (T : ℤ)*n : ℤ) : ℝ)|) ≤ _
    push_cast
    rw [mul_add] at hh
    change w n * _ ≤ _ at hh
    calc
      _ ≤ w n * Real.log (2*T) + w n * Real.log (2+|(n : ℝ)|) := hh
      _ ≤ _ := by rw [hw n]; exact add_le_add_right (sinc_affine_bound δ hδ n) _
  have hnon (n : ℤ) : 0 ≤ f (e n) :=
    mul_nonneg (sincWeight_nonneg _ _) (Real.log_nonneg (by have := abs_nonneg ((e n).val : ℝ); linarith))
  have hs := (hwS.summable.mul_right (Real.log (2*T))).add envelope_summable
  have hf : Summable (f ∘ e) := Summable.of_nonneg_of_le hnon hle hs
  refine ⟨e.summable_iff.mp hf, ?_⟩
  change (∑' t, f t) ≤ _
  rw [← e.tsum_eq f]
  calc
    _ ≤ (∑' n, (w n * Real.log (2*T) + envelope n)) := hf.tsum_le_tsum hle hs
    _ = _ := by rw [Summable.tsum_add (hwS.summable.mul_right _) envelope_summable,
      hwS.summable.tsum_mul_right, hwS.tsum_eq, one_mul]

set_option maxHeartbeats 800000 in
/-- A uniform first logarithmic moment for the full integer smoothing measure. -/
theorem sincWeight_moment_bound (T : ℕ) (M : ℝ) (hT : 1 ≤ T) (hM : 2 ≤ M) :
    Summable (fun t : ℤ => sincWeight T t * (M + Real.log (2*T) + Real.log (2+|(t : ℝ)|))) ∧
    (∑' t : ℤ, sincWeight T t * (M + Real.log (2*T) + Real.log (2+|(t : ℝ)|))) ≤
      78 * T * (M + Real.log (2*T)) := by
  let C₀ := ∑' n, envelope n
  have hC₁ : C₀ ≤ 76 := envelope_tsum_le
  haveI : NeZero T := ⟨by omega⟩
  have hTr : (1:ℝ) ≤ T := by exact_mod_cast hT
  let r (t : ℤ) : ZMod T := t
  let f (t : ℤ) := sincWeight T t * Real.log (2+|(t : ℝ)|)
  let g (y : Σ b : ZMod T, {t : ℤ // r t = b}) := f y.2.val
  let e := Equiv.sigmaFiberEquiv r
  have hfiber (b : ZMod T) : Summable (fun t : {t : ℤ // r t = b} => f t) ∧
      (∑' t : {t : ℤ // r t = b}, f t) ≤ Real.log (2*T) + C₀ := logMoment_residue T hT b
  have hg₀ (y : Σ b : ZMod T, {t : ℤ // r t = b}) : 0 ≤ g y := by
    change 0 ≤ sincWeight T y.2.val * Real.log (2+|(y.2.val : ℝ)|)
    exact mul_nonneg (sincWeight_nonneg _ _) (Real.log_nonneg (by linarith [abs_nonneg (y.2.val : ℝ)]))
  have hg : Summable g := (summable_sigma_of_nonneg hg₀).2
      ⟨fun b => (hfiber b).1, Summable.of_finite⟩
  have hf : Summable f := e.summable_iff.mp hg
  have hsum : (∑' t, f t) ≤ T * (Real.log (2*T) + C₀) := by
    rw [← e.tsum_eq f]
    change (∑' y, g y) ≤ _
    rw [hg.tsum_sigma' (fun b => (hfiber b).1), tsum_fintype]
    calc
      _ ≤ ∑ _ : ZMod T, (Real.log (2*T) + C₀) := Finset.sum_le_sum fun b _ => (hfiber b).2
      _ = _ := by simp [ZMod.card, mul_add]
  have hW := hasSum_sincWeight T hTr
  have heq (t : ℤ) : sincWeight T t * (M + Real.log (2*T) + Real.log (2+|(t : ℝ)|)) =
      sincWeight T t * (M + Real.log (2*T)) + f t := mul_add _ _ _
  simp_rw [heq]
  refine ⟨(hW.summable.mul_right _).add hf, ?_⟩
  change (∑' t, (sincWeight T t * (M + Real.log (2*T)) + f t)) ≤ _
  rw [Summable.tsum_add (hW.summable.mul_right _) hf, hW.summable.tsum_mul_right, hW.tsum_eq]
  have hlog : 0 ≤ Real.log (2*(T:ℝ)) := Real.log_nonneg (by linarith)
  calc
    _ ≤ T * (M + Real.log (2*T)) + T * (Real.log (2*T) + C₀) := add_le_add_right hsum _
    _ ≤ _ := by
      have hk : M + Real.log (2*T) + (Real.log (2*T) + C₀) ≤ 78 * (M + Real.log (2*T)) := by
        linarith only [hC₁, hM, hlog]
      rw [← mul_add, mul_comm (78 : ℝ) (T : ℝ), mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)

/-- Uniform moment estimate in existential form. -/
theorem sincWeight_moment : ∃ C : ℝ, 0 < C ∧ ∀ (T : ℕ) (M : ℝ), 1 ≤ T → 2 ≤ M →
    Summable (fun t : ℤ => sincWeight T t * (M + Real.log (2*T) + Real.log (2+|(t : ℝ)|))) ∧
    (∑' t : ℤ, sincWeight T t * (M + Real.log (2*T) + Real.log (2+|(t : ℝ)|))) ≤
      C * T * (M + Real.log (2*T)) :=
  ⟨78, by norm_num, sincWeight_moment_bound⟩

end Hilbert326.Revised
