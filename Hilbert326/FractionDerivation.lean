module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-! Extension of a derivation to a fraction field by localizing its map to
dual numbers. -/

public noncomputable section

namespace Hilbert326.Revised

open scoped nonZeroDivisors

variable {k A L : Type*} [Field k] [CommRing A] [IsDomain A] [Field L]
  [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L] [IsFractionRing A L]

private def derivationDualMap (D : Derivation k A L) : A →+* TrivSqZeroExt L L where
  toFun a := ⟨algebraMap A L a, D a⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by
    ext
    · change algebraMap A L (a + b) = algebraMap A L a + algebraMap A L b
      exact map_add (algebraMap A L) a b
    · change D (a + b) = D a + D b
      exact map_add D a b
  map_mul' a b := by
    ext
    · exact map_mul (algebraMap A L) a b
    · change D (a * b) = algebraMap A L a * D b + D a * algebraMap A L b
      simp only [D.leibniz, Algebra.smul_def, mul_comm (D a)]

private theorem derivationDualMap_unit (D : Derivation k A L) (a : A⁰) :
    IsUnit (derivationDualMap D (a : A)) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  apply isUnit_iff_ne_zero.mpr
  intro h
  change algebraMap A L (a : A) = 0 at h
  exact (mem_nonZeroDivisors_iff_ne_zero.mp a.property)
    (IsFractionRing.injective A L (h.trans (map_zero (algebraMap A L)).symm))

private def fractionDerivationDual (D : Derivation k A L) : L →+* TrivSqZeroExt L L :=
  IsLocalization.lift (M := A⁰) (derivationDualMap_unit D)

private theorem fractionDerivationDual_algebraMap (D : Derivation k A L) (a : A) :
    fractionDerivationDual D (algebraMap A L a) = derivationDualMap D a :=
  IsLocalization.lift_eq (M := A⁰) (derivationDualMap_unit D) a

private theorem fractionDerivationDual_fst (D : Derivation k A L) (x : L) :
    (fractionDerivationDual D x).fst = x := by
  suffices (TrivSqZeroExt.fstHom L L L).toRingHom.comp (fractionDerivationDual D) =
      RingHom.id L from RingHom.congr_fun this x
  apply IsLocalization.ringHom_ext A⁰
  ext a
  change (fractionDerivationDual D (algebraMap A L a)).fst = algebraMap A L a
  rw [fractionDerivationDual_algebraMap]
  rfl

private theorem fractionDerivationDual_snd_algebraMap_base (D : Derivation k A L) (a : k) :
    (fractionDerivationDual D (algebraMap k L a)).snd = 0 := by
  rw [IsScalarTower.algebraMap_apply k A L, fractionDerivationDual_algebraMap]
  exact D.map_algebraMap a

/-- A derivation of a domain valued in its fraction field extends to the
fraction field. -/
def fractionDerivation (D : Derivation k A L) : Derivation k L L where
  toFun x := (fractionDerivationDual D x).snd
  map_add' x y := by rw [map_add, TrivSqZeroExt.snd_add]
  map_smul' r x := by
    change (fractionDerivationDual D (r • x)).snd = r • (fractionDerivationDual D x).snd
    rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, fractionDerivationDual_fst,
        fractionDerivationDual_snd_algebraMap_base]
    simp [Algebra.smul_def]
  map_one_eq_zero' := by
    change (fractionDerivationDual D 1).snd = 0
    simp
  leibniz' x y := by
    change (fractionDerivationDual D (x*y)).snd = _
    rw [map_mul, TrivSqZeroExt.snd_mul, fractionDerivationDual_fst, fractionDerivationDual_fst]
    simp [MulOpposite.smul_eq_mul_unop, mul_comm]

/-- The fraction-field derivation agrees with the original derivation on
the embedded domain. -/
@[simp] theorem fractionDerivation_algebraMap (D : Derivation k A L) (a : A) :
    fractionDerivation D (algebraMap A L a) = D a := by
  change (fractionDerivationDual D (algebraMap A L a)).snd = D a
  rw [fractionDerivationDual_algebraMap]
  rfl

end Hilbert326.Revised
