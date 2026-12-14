module

public import Hilbert326.RuppertEquation
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! The finite matrix of the total-degree version of Ruppert's equation. -/

@[expose] public noncomputable section

namespace Hilbert326.Revised

open MvPolynomial

/-- The monomials of total degree at most d. -/
abbrev RuppertMonomial (d : ℕ) :=
  {s : Fin 2 →₀ ℕ | s.sum (fun _ n => n) ≤ d}

theorem ruppertMonomial_coordinate_le {d : ℕ} (s : RuppertMonomial d) (i : Fin 2) :
    s.val i ≤ d := by
  have hs := s.property
  change s.val.sum (fun _ n => n) ≤ d at hs
  have hd : s.val 0 + s.val 1 ≤ d := by
    rw [Finsupp.sum_fintype s.val (fun (_ : Fin 2) n => n) (fun _ => rfl),
      Fin.sum_univ_two] at hs
    exact hs
  fin_cases i
  · change s.val 0 ≤ d
    omega
  · change s.val 1 ≤ d
    omega

private def ruppertMonomialEmbedding (d : ℕ) : RuppertMonomial d ↪ Fin 2 → Fin (d+1) where
  toFun s i := ⟨s.val i, Nat.lt_succ_of_le (ruppertMonomial_coordinate_le s i)⟩
  inj' := fun a b h => Subtype.ext (Finsupp.ext fun i => congrArg
    (fun f : Fin 2 → Fin (d+1) => (f i).val) h)

instance (d : ℕ) : Finite (RuppertMonomial d) :=
  Finite.of_injective _ (ruppertMonomialEmbedding d).injective

noncomputable instance (d : ℕ) : Fintype (RuppertMonomial d) := Fintype.ofFinite _

/-- The determinant will have no more than twice this many columns. -/
theorem ruppertMonomial_card_le (d : ℕ) :
    Fintype.card (RuppertMonomial d) ≤ (d+1)^2 := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective _ (ruppertMonomialEmbedding d).injective

abbrev ruppertSpace (k : Type*) [CommRing k] (d : ℕ) :=
  restrictTotalDegree (Fin 2) k d

/-- The standard monomial basis on the polynomials of bounded degree. -/
def ruppertBasis (k : Type*) [CommRing k] (d : ℕ) : Module.Basis (RuppertMonomial d) k
    (ruppertSpace k d) :=
  basisRestrictSupport k _

variable {k : Type*} [CommRing k]

theorem ruppertEquation_degree_le (d : ℕ) (F G H : MvPolynomial (Fin 2) k)
    (hF : F.totalDegree ≤ d) (hG : G.totalDegree ≤ d-1) (hH : H.totalDegree ≤ d-1) :
    (ruppertEquation (0 : Fin 2) 1 F G H).totalDegree ≤ d + (d-1) := by
  have pd (i : Fin 2) (P : MvPolynomial (Fin 2) k) :
      (pderiv i P).totalDegree ≤ P.totalDegree :=
    (ruppert_pderiv_totalDegree_le i P).trans (Nat.sub_le ..)
  have hS := (totalDegree_sub (pderiv 1 G) (pderiv 0 H)).trans
    (max_le ((pd 1 G).trans hG) ((pd 0 H).trans hH))
  unfold ruppertEquation
  exact (totalDegree_add _ _).trans (max_le
    ((totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (Nat.add_le_add hF hS))
      ((totalDegree_mul _ _).trans (Nat.add_le_add ((pd 1 F).trans hF) hG))))
    ((totalDegree_mul _ _).trans (Nat.add_le_add ((pd 0 F).trans hF) hH)))

/-- The linear map whose kernel consists of closed forms with denominator F
and bounded numerators. -/
def ruppertOperator (d : ℕ) (F : MvPolynomial (Fin 2) k) (hF : F.totalDegree ≤ d) :
    (ruppertSpace k (d-1) × ruppertSpace k (d-1)) →ₗ[k] ruppertSpace k (d+(d-1)) where
  toFun v := ⟨ruppertEquation (0 : Fin 2) 1 F v.1 v.2, (mem_restrictTotalDegree _ _ _).mpr
    (ruppertEquation_degree_le d F _ _ hF
      ((mem_restrictTotalDegree _ _ _).mp v.1.property)
      ((mem_restrictTotalDegree _ _ _).mp v.2.property))⟩
  map_add' v w := by
    apply Subtype.ext
    change ruppertEquation (0 : Fin 2) 1 F (v.1.val + w.1.val) (v.2.val + w.2.val) = _
    change _ = ruppertEquation (0 : Fin 2) 1 F v.1.val v.2.val +
      ruppertEquation (0 : Fin 2) 1 F w.1.val w.2.val
    simp only [ruppertEquation, map_add]
    ring
  map_smul' c v := by
    apply Subtype.ext
    change ruppertEquation (0 : Fin 2) 1 F (c • v.1.val) (c • v.2.val) =
      c • ruppertEquation (0 : Fin 2) 1 F v.1.val v.2.val
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, ruppertEquation, pderiv_C_mul]
    ring

/-- The coefficient matrix of the Ruppert operator. -/
def ruppertMatrix (d : ℕ) (F : MvPolynomial (Fin 2) k) (hF : F.totalDegree ≤ d) :
    Matrix (RuppertMonomial (d+(d-1))) (RuppertMonomial (d-1) ⊕ RuppertMonomial (d-1)) k :=
  LinearMap.toMatrix ((ruppertBasis k (d-1)).prod (ruppertBasis k (d-1)))
    (ruppertBasis k (d+(d-1))) (ruppertOperator d F hF)

end Hilbert326.Revised
