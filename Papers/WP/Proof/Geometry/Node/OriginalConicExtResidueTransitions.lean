import Papers.WP.Proof.Geometry.Node.OriginalConicAdjunctionCharts
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Genuine localized differentials and free-resolution transition maps. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ConicNativeExt
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HypersurfaceExt OriginalMarkedCartier
open scoped TensorProduct

universe u
section RankTwo
variable {A : Type u} [CommRing A] {M : Type u} [AddCommGroup M] [Module A M]

/-- Coordinates of the genuine second exterior power in its ordered exterior basis. -/
def determinantCoordinate (b : Module.Basis (Fin 2) A M) : (⋀[A]^2 M) ≃ₗ[A] A :=
  (b.exteriorPower 2).repr.trans (Finsupp.uniqueLinearEquiv A A fullPair)

theorem determinantCoordinate_wedge (b : Module.Basis (Fin 2) A M) (v : Fin 2 → M) :
    determinantCoordinate b (exteriorPower.ιMulti A 2 v) =
      b.repr (v 0) 0 * b.repr (v 1) 1 - b.repr (v 0) 1 * b.repr (v 1) 0 := by
  change (b.exteriorPower 2).repr (exteriorPower.ιMulti A 2 v) fullPair = _
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  change (Matrix.of (fun i j : Fin 2 =>
    b.repr (v i) ((Set.powersetCard.ofFinEmbEquiv.symm fullPair : Fin 2 → Fin 2) j))).det = _
  rw [fullPair_embedding]
  exact Matrix.det_fin_two _

end RankTwo

variable (R : Type u) [CommRing R]

abbrev ambientLocalization (s : ambientRing R) := Localization.Away s
abbrev localizedDifferentials (s : ambientRing R) := Ω[ambientLocalization R s⁄R]
abbrev localizedTop (s : ambientRing R) :=
  ⋀[ambientLocalization R s]^2 (localizedDifferentials R s)

/-- The basis is transported through the stock formally-étale Kähler base-change isomorphism. -/
def localizedKaehlerBasis (s : ambientRing R) :
    Module.Basis (Fin 2) (ambientLocalization R s) (localizedDifferentials R s) :=
  ((KaehlerDifferential.mvPolynomialBasis R (Fin 2)).baseChange (ambientLocalization R s)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (ambientRing R)
      (ambientLocalization R s))

def localizedCoordinate (s : ambientRing R) (i : Fin 2) : ambientLocalization R s :=
  algebraMap (ambientRing R) (ambientLocalization R s) (MvPolynomial.X i)

theorem localizedKaehlerBasis_apply (s : ambientRing R) (i : Fin 2) :
    localizedKaehlerBasis R s i =
      KaehlerDifferential.D R (ambientLocalization R s) (localizedCoordinate R s i) := by
  rw [localizedKaehlerBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.mvPolynomialBasis_apply]
  exact ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (ambientRing R)
    (ambientLocalization R s)).symm_apply_eq.mp
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap
        R (ambientRing R) (ambientLocalization R s) (MvPolynomial.X i))).symm

def localizedTopCoordinate (s : ambientRing R) :
    localizedTop R s ≃ₗ[ambientLocalization R s] ambientLocalization R s :=
  determinantCoordinate (localizedKaehlerBasis R s)

def localizedVolume (s : ambientRing R) : localizedTop R s :=
  (localizedTopCoordinate R s).symm 1

@[simp] theorem localizedTopCoordinate_volume (s : ambientRing R) :
    localizedTopCoordinate R s (localizedVolume R s) = 1 :=
  (localizedTopCoordinate R s).apply_symm_apply 1

theorem localizedVolume_eq_wedge (s : ambientRing R) :
    localizedVolume R s = exteriorPower.ιMulti (ambientLocalization R s) 2
      (fun i : Fin 2 =>
        KaehlerDifferential.D R (ambientLocalization R s) (localizedCoordinate R s i)) := by
  apply (localizedTopCoordinate R s).injective
  rw [localizedTopCoordinate_volume, localizedTopCoordinate, determinantCoordinate_wedge]
  simp only [← localizedKaehlerBasis_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, sub_zero]

/-- Localized nonzero-divisors follow from the actual localization theorem. -/
theorem localized_regular (s f : ambientRing R) (hf : IsRegular f) :
    IsRegular (algebraMap (ambientRing R) (ambientLocalization R s) f) :=
  isRegular_iff_mem_nonZeroDivisors.mpr
    (IsLocalization.nonZeroDivisors_le_comap (S := ambientLocalization R s)
      (Submonoid.powers s) hf.mem_nonZeroDivisors)

abbrev localizedExt (s : ambientRing R) (f : ambientLocalization R s) :=
  nativeExtOne (ambientLocalization R s) f (localizedTop R s)

def localizedExtFrame (s : ambientRing R) (f : ambientLocalization R s) (hf : IsRegular f) :
    quotientRing (ambientLocalization R s) f ≃ₗ[ambientLocalization R s] localizedExt R s f :=
  nativeUnitEquiv (ambientLocalization R s) f hf ≪≫ₗ
    nativeCoefficientEquiv (ambientLocalization R s) f (ambientLocalization R s)
      (localizedTop R s) hf (localizedTopCoordinate R s).symm

@[simp] theorem localizedExtFrame_mk (s : ambientRing R) (f : ambientLocalization R s)
    (hf : IsRegular f) (a : ambientLocalization R s) :
    localizedExtFrame R s f hf (Ideal.Quotient.mk _ a) =
      connecting (ambientLocalization R s) f (localizedTop R s) hf
        (a • localizedVolume R s) := by
  rw [localizedExtFrame, LinearEquiv.trans_apply, nativeUnitEquiv_mk,
    nativeCoefficientEquiv_connecting]
  congr 1
  simpa only [localizedVolume, smul_eq_mul, mul_one] using
    (localizedTopCoordinate R s).symm.map_smul a (1 : ambientLocalization R s)

def coordinateUnit (i : Fin 2) : (ambientLocalization R (MvPolynomial.X i))ˣ :=
  (IsLocalization.Away.algebraMap_isUnit
    (S := ambientLocalization R (MvPolynomial.X i)) (MvPolynomial.X i : ambientRing R)).unit

@[simp] theorem coordinateUnit_val (i : Fin 2) :
    (coordinateUnit R i : ambientLocalization R (MvPolynomial.X i)) =
      localizedCoordinate R (MvPolynomial.X i) i := by
  exact IsUnit.unit_spec
    (IsLocalization.Away.algebraMap_isUnit
      (S := ambientLocalization R (MvPolynomial.X i)) (MvPolynomial.X i : ambientRing R))

theorem localizedBasis_repr_D (s : ambientRing R) (i : Fin 2) :
    (localizedKaehlerBasis R s).repr
      (KaehlerDifferential.D R (ambientLocalization R s) (localizedCoordinate R s i)) =
        Finsupp.single i 1 := by
  rw [← localizedKaehlerBasis_apply]
  exact (localizedKaehlerBasis R s).repr_self i

section UnitDerivative
variable {A : Type u} [CommRing A] [Algebra R A] {M : Type u}
  [AddCommGroup M] [Module A M] [Module R M]

theorem derivation_unit_inverse (D : Derivation R A M) (a : Aˣ) :
    D (a⁻¹ : Aˣ) = -(↑(a⁻¹) : A) ^ 2 • D (a : A) :=
  D.leibniz_of_mul_eq_one a.inv_val

/-- The relation multiplier for changing the X chart to the Y chart. -/
theorem infinity_relation_change (a : Aˣ) (z t : A) :
    (a : A) - t * z ^ 2 =
      (a : A) ^ 2 * ((a⁻¹ : Aˣ) - t * (z * (a⁻¹ : Aˣ)) ^ 2) := by
  symm
  calc
    _ = ((a : A) * (a⁻¹ : Aˣ)) * (a : A) -
      t * z ^ 2 * ((a : A) * (a⁻¹ : Aˣ)) ^ 2 := by ring
    _ = _ := by rw [Units.mul_inv]; ring

/-- The relation multiplier for changing an infinity chart to the Z chart. -/
theorem infinity_z_relation_change (z : Aˣ) (y t : A) :
    y - t * (z : A) ^ 2 =
      (z : A) ^ 2 * ((z⁻¹ : Aˣ) * (y * (z⁻¹ : Aˣ)) - t) := by
  symm
  calc
    _ = y * ((z : A) * (z⁻¹ : Aˣ)) ^ 2 - t * (z : A) ^ 2 := by ring
    _ = _ := by rw [Units.mul_inv]; ring

end UnitDerivative

/-- The proved native frame recovers the literal quotient coefficient of a connecting class. -/
theorem localizedExtFrame_symm_connecting (s : ambientRing R) (f : ambientLocalization R s)
    (hf : IsRegular f) (a : ambientLocalization R s) :
    (localizedExtFrame R s f hf).symm
      (connecting (ambientLocalization R s) f (localizedTop R s) hf
        (a • localizedVolume R s)) = Ideal.Quotient.mk _ a := by
  exact (localizedExtFrame R s f hf).symm_apply_eq.mpr
    (localizedExtFrame_mk R s f hf a).symm

abbrev xyAmbient := ambientLocalization R (MvPolynomial.X 0)

def xyNewCoordinate (i : Fin 2) : xyAmbient R :=
  ![(↑((coordinateUnit R 0)⁻¹) : xyAmbient R),
    localizedCoordinate R (MvPolynomial.X 0) 1 * (coordinateUnit R 0)⁻¹] i

/-- Minus dx∧dw is the correctly oriented Y-chart volume pulled back to the X overlap. -/
def xyOtherVolume : localizedTop R (MvPolynomial.X 0) :=
  -exteriorPower.ιMulti (xyAmbient R) 2
    (fun i : Fin 2 => KaehlerDifferential.D R (xyAmbient R) (xyNewCoordinate R i))

theorem xyNewCoordinate_D_zero :
    KaehlerDifferential.D R (xyAmbient R) (xyNewCoordinate R 0) =
      -(↑((coordinateUnit R 0)⁻¹) : xyAmbient R) ^ 2 •
        KaehlerDifferential.D R (xyAmbient R)
          (localizedCoordinate R (MvPolynomial.X 0) 0) := by
  change KaehlerDifferential.D R (xyAmbient R) (↑((coordinateUnit R 0)⁻¹)) = _
  rw [derivation_unit_inverse, coordinateUnit_val]

theorem xyNewCoordinate_D_one :
    KaehlerDifferential.D R (xyAmbient R) (xyNewCoordinate R 1) =
      localizedCoordinate R (MvPolynomial.X 0) 1 •
        KaehlerDifferential.D R (xyAmbient R) (xyNewCoordinate R 0) +
      (↑((coordinateUnit R 0)⁻¹) : xyAmbient R) •
        KaehlerDifferential.D R (xyAmbient R)
          (localizedCoordinate R (MvPolynomial.X 0) 1) := by
  exact (KaehlerDifferential.D R (xyAmbient R)).leibniz _ _

theorem xyOtherVolume_coordinate :
    localizedTopCoordinate R (MvPolynomial.X 0) (xyOtherVolume R) =
      (↑((coordinateUnit R 0)⁻¹) : xyAmbient R) ^ 3 := by
  rw [xyOtherVolume, map_neg, localizedTopCoordinate, determinantCoordinate_wedge]
  simp only [xyNewCoordinate_D_zero, xyNewCoordinate_D_one, map_smul, map_add,
    localizedBasis_repr_D, Finsupp.smul_apply, Finsupp.add_apply,
    Finsupp.single_apply, smul_eq_mul]
  simp only [show (0 : Fin 2) ≠ 1 from by decide,
    show (1 : Fin 2) ≠ 0 from by decide, ite_false, ite_true]
  ring

theorem xyOtherVolume_eq : xyOtherVolume R =
    (↑((coordinateUnit R 0)⁻¹) : xyAmbient R) ^ 3 •
      localizedVolume R (MvPolynomial.X 0) := by
  apply (localizedTopCoordinate R (MvPolynomial.X 0)).injective
  rw [xyOtherVolume_coordinate, map_smul, localizedTopCoordinate_volume, smul_eq_mul, mul_one]

def xySourceEquation (t : R) : xyAmbient R :=
  algebraMap (ambientRing R) (xyAmbient R) (infinityEquation R t)

def xyTargetEquation (t : R) : xyAmbient R :=
  xyNewCoordinate R 0 - algebraMap R (xyAmbient R) t * xyNewCoordinate R 1 ^ 2

theorem xyEquation_factor (t : R) :
    xySourceEquation R t = (coordinateUnit R 0 : xyAmbient R) ^ 2 * xyTargetEquation R t := by
  have h := infinity_relation_change (coordinateUnit R 0)
    (localizedCoordinate R (MvPolynomial.X 0) 1) (algebraMap R (xyAmbient R) t)
  rw [coordinateUnit_val] at h
  change algebraMap (ambientRing R) (xyAmbient R)
      (MvPolynomial.X 0 - MvPolynomial.C t * MvPolynomial.X 1 ^ 2) = _
  simp only [map_sub, map_mul, map_pow]
  exact h

theorem xySourceEquation_regular (t : R) : IsRegular (xySourceEquation R t) :=
  localized_regular R (MvPolynomial.X 0) (infinityEquation R t) (infinityEquation_regular R t)

theorem xyTargetEquation_regular (t : R) : IsRegular (xyTargetEquation R t) := by
  have h := xySourceEquation_regular R t
  rw [xyEquation_factor] at h
  exact h.of_mul_right

/-- This is the actual stock Ext pullback of the explicit chain map, not an assigned multiplier. -/
def xyNativeTransition (t : R) :
    localizedExt R (MvPolynomial.X 0) (xyTargetEquation R t) →ₗ[xyAmbient R]
      localizedExt R (MvPolynomial.X 0) (xySourceEquation R t) :=
  factorExtPull (xyAmbient R) (xySourceEquation R t) (localizedTop R (MvPolynomial.X 0))
    (xyTargetEquation R t) ((coordinateUnit R 0 : xyAmbient R) ^ 2) (xyEquation_factor R t)

set_option maxHeartbeats 800000 in
-- Native Ext over the original ambient localization requires nested scalar/module reductions.
theorem xyNativeTransition_generator (t : R) :
    xyNativeTransition R t
      (connecting (xyAmbient R) (xyTargetEquation R t) (localizedTop R (MvPolynomial.X 0))
        (xyTargetEquation_regular R t) (xyOtherVolume R)) =
    (↑((coordinateUnit R 0)⁻¹) : xyAmbient R) •
      connecting (xyAmbient R) (xySourceEquation R t) (localizedTop R (MvPolynomial.X 0))
        (xySourceEquation_regular R t) (localizedVolume R (MvPolynomial.X 0)) := by
  rw [xyNativeTransition, factorExtPull_connecting (xyAmbient R) (xySourceEquation R t)
    (localizedTop R (MvPolynomial.X 0)) (xyTargetEquation R t)
    ((coordinateUnit R 0 : xyAmbient R) ^ 2) (xyEquation_factor R t)
    (xySourceEquation_regular R t) (xyTargetEquation_regular R t), xyOtherVolume_eq, smul_smul]
  have h : (coordinateUnit R 0 : xyAmbient R) ^ 2 *
      (↑((coordinateUnit R 0)⁻¹) : xyAmbient R) ^ 3 =
        (↑((coordinateUnit R 0)⁻¹) : xyAmbient R) := by
    calc
      _ = ((coordinateUnit R 0 : xyAmbient R) * ↑((coordinateUnit R 0)⁻¹)) ^ 2 *
        ↑((coordinateUnit R 0)⁻¹) := by ring
      _ = _ := by rw [Units.mul_inv]; simp only [one_pow, one_mul]
  rw [h, map_smul]

set_option maxHeartbeats 800000 in
-- Computing the inverse native Ext frame unfolds the quotient module and connecting map.
/-- The stock Ext chain map has the actual inverse-coordinate quotient coefficient. -/
theorem xyNativeTransition_coefficient (t : R) :
    (localizedExtFrame R (MvPolynomial.X 0) (xySourceEquation R t)
      (xySourceEquation_regular R t)).symm
        (xyNativeTransition R t
          (connecting (xyAmbient R) (xyTargetEquation R t) (localizedTop R (MvPolynomial.X 0))
            (xyTargetEquation_regular R t) (xyOtherVolume R))) =
      Ideal.Quotient.mk _ (↑((coordinateUnit R 0)⁻¹) : xyAmbient R) := by
  rw [xyNativeTransition_generator, ← map_smul, localizedExtFrame_symm_connecting]

abbrev xzAmbient := ambientLocalization R (MvPolynomial.X 1)

def xzInverse : xzAmbient R := (↑((coordinateUnit R 1)⁻¹) : xzAmbient R)

def xzProduct : xzAmbient R := localizedCoordinate R (MvPolynomial.X 1) 0 * xzInverse R

/-- b=false is the X chart; b=true is the Y chart, keeping the original XYZ labels. -/
def xzNewCoordinate (b : Bool) (i : Fin 2) : xzAmbient R :=
  if b then ![xzProduct R, xzInverse R] i else ![xzInverse R, xzProduct R] i

def infinityOrientedVolume (b : Bool) : localizedTop R (MvPolynomial.X 1) :=
  if b then -localizedVolume R (MvPolynomial.X 1) else localizedVolume R (MvPolynomial.X 1)

def xzOtherVolume (b : Bool) : localizedTop R (MvPolynomial.X 1) :=
  exteriorPower.ιMulti (xzAmbient R) 2
    (fun i : Fin 2 => KaehlerDifferential.D R (xzAmbient R) (xzNewCoordinate R b i))

theorem xzInverse_D : KaehlerDifferential.D R (xzAmbient R) (xzInverse R) =
    -(xzInverse R) ^ 2 • KaehlerDifferential.D R (xzAmbient R)
      (localizedCoordinate R (MvPolynomial.X 1) 1) := by
  change KaehlerDifferential.D R (xzAmbient R) (↑((coordinateUnit R 1)⁻¹)) = _
  rw [derivation_unit_inverse, coordinateUnit_val]
  rfl

theorem xzProduct_D : KaehlerDifferential.D R (xzAmbient R) (xzProduct R) =
    localizedCoordinate R (MvPolynomial.X 1) 0 •
      KaehlerDifferential.D R (xzAmbient R) (xzInverse R) +
    xzInverse R • KaehlerDifferential.D R (xzAmbient R)
      (localizedCoordinate R (MvPolynomial.X 1) 0) :=
  (KaehlerDifferential.D R (xzAmbient R)).leibniz _ _

theorem xzOtherVolume_coordinate (b : Bool) :
    localizedTopCoordinate R (MvPolynomial.X 1) (xzOtherVolume R b) =
      (xzInverse R) ^ 3 * (if b then -1 else 1) := by
  rw [xzOtherVolume, localizedTopCoordinate, determinantCoordinate_wedge]
  cases b <;> simp only [xzNewCoordinate, Bool.false_eq_true, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, xzInverse_D, xzProduct_D,
    map_smul, map_add, localizedBasis_repr_D, Finsupp.smul_apply,
    Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
  all_goals
    simp only [show (0 : Fin 2) ≠ 1 from by decide,
      show (1 : Fin 2) ≠ 0 from by decide, ite_false]
    ring

theorem xzOtherVolume_eq (b : Bool) : xzOtherVolume R b =
    (xzInverse R) ^ 3 • infinityOrientedVolume R b := by
  apply (localizedTopCoordinate R (MvPolynomial.X 1)).injective
  rw [xzOtherVolume_coordinate, map_smul]
  cases b <;> simp only [infinityOrientedVolume, Bool.false_eq_true, ↓reduceIte,
    map_neg, localizedTopCoordinate_volume, smul_eq_mul]

def xzSourceEquation (t : R) : xzAmbient R :=
  algebraMap (ambientRing R) (xzAmbient R) (infinityEquation R t)

def xzTargetEquation (b : Bool) (t : R) : xzAmbient R :=
  xzNewCoordinate R b 0 * xzNewCoordinate R b 1 - algebraMap R (xzAmbient R) t

theorem xzEquation_factor (b : Bool) (t : R) :
    xzSourceEquation R t = (coordinateUnit R 1 : xzAmbient R) ^ 2 *
      xzTargetEquation R b t := by
  have h := infinity_z_relation_change (coordinateUnit R 1)
    (localizedCoordinate R (MvPolynomial.X 1) 0) (algebraMap R (xzAmbient R) t)
  rw [coordinateUnit_val] at h
  change algebraMap (ambientRing R) (xzAmbient R)
      (MvPolynomial.X 0 - MvPolynomial.C t * MvPolynomial.X 1 ^ 2) = _
  simp only [map_sub, map_mul, map_pow]
  have ht : algebraMap (ambientRing R) (xzAmbient R) (MvPolynomial.C t) =
      algebraMap R (xzAmbient R) t :=
    (IsScalarTower.algebraMap_apply R (ambientRing R) (xzAmbient R) t).symm
  rw [ht, coordinateUnit_val]
  cases b
  · exact h
  · change localizedCoordinate R (MvPolynomial.X 1) 0 -
        algebraMap R (xzAmbient R) t * localizedCoordinate R (MvPolynomial.X 1) 1 ^ 2 =
      localizedCoordinate R (MvPolynomial.X 1) 1 ^ 2 *
        (xzProduct R * xzInverse R - algebraMap R (xzAmbient R) t)
    rw [mul_comm (xzProduct R) (xzInverse R)]
    exact h

theorem xzSourceEquation_regular (t : R) : IsRegular (xzSourceEquation R t) :=
  localized_regular R (MvPolynomial.X 1) (infinityEquation R t) (infinityEquation_regular R t)

theorem xzTargetEquation_regular (b : Bool) (t : R) : IsRegular (xzTargetEquation R b t) := by
  have h := xzSourceEquation_regular R t
  rw [xzEquation_factor R b t] at h
  exact h.of_mul_right

def xzNativeTransition (b : Bool) (t : R) :
    localizedExt R (MvPolynomial.X 1) (xzTargetEquation R b t) →ₗ[xzAmbient R]
      localizedExt R (MvPolynomial.X 1) (xzSourceEquation R t) :=
  factorExtPull (xzAmbient R) (xzSourceEquation R t) (localizedTop R (MvPolynomial.X 1))
    (xzTargetEquation R b t) ((coordinateUnit R 1 : xzAmbient R) ^ 2) (xzEquation_factor R b t)

set_option maxHeartbeats 800000 in
-- Native Ext over the original ambient localization requires nested scalar/module reductions.
theorem xzNativeTransition_generator (b : Bool) (t : R) :
    xzNativeTransition R b t
      (connecting (xzAmbient R) (xzTargetEquation R b t) (localizedTop R (MvPolynomial.X 1))
        (xzTargetEquation_regular R b t) (xzOtherVolume R b)) =
    xzInverse R •
      connecting (xzAmbient R) (xzSourceEquation R t) (localizedTop R (MvPolynomial.X 1))
        (xzSourceEquation_regular R t) (infinityOrientedVolume R b) := by
  rw [xzNativeTransition, factorExtPull_connecting (xzAmbient R) (xzSourceEquation R t)
    (localizedTop R (MvPolynomial.X 1)) (xzTargetEquation R b t)
    ((coordinateUnit R 1 : xzAmbient R) ^ 2) (xzEquation_factor R b t)
    (xzSourceEquation_regular R t) (xzTargetEquation_regular R b t), xzOtherVolume_eq, smul_smul]
  have h : (coordinateUnit R 1 : xzAmbient R) ^ 2 * (xzInverse R) ^ 3 = xzInverse R := by
    calc
      _ = ((coordinateUnit R 1 : xzAmbient R) * ↑((coordinateUnit R 1)⁻¹)) ^ 2 *
        ↑((coordinateUnit R 1)⁻¹) := by unfold xzInverse; ring
      _ = _ := by rw [Units.mul_inv]; simp only [one_pow, one_mul]; rfl
  rw [h, map_smul]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
-- The two source orientations require nested native Ext/module reductions.
/-- Quotient coordinates are measured in the same oriented source volume as the global atlas. -/
theorem xzNativeTransition_coefficient (b : Bool) (t : R) :
    (if b then -((localizedExtFrame R (MvPolynomial.X 1) (xzSourceEquation R t)
        (xzSourceEquation_regular R t)).symm
          (xzNativeTransition R b t
            (connecting (xzAmbient R) (xzTargetEquation R b t) (localizedTop R (MvPolynomial.X 1))
              (xzTargetEquation_regular R b t) (xzOtherVolume R b))))
      else (localizedExtFrame R (MvPolynomial.X 1) (xzSourceEquation R t)
        (xzSourceEquation_regular R t)).symm
          (xzNativeTransition R b t
            (connecting (xzAmbient R) (xzTargetEquation R b t) (localizedTop R (MvPolynomial.X 1))
              (xzTargetEquation_regular R b t) (xzOtherVolume R b)))) =
      Ideal.Quotient.mk _ (xzInverse R) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [xzNativeTransition_generator]
    change (localizedExtFrame R (MvPolynomial.X 1) (xzSourceEquation R t)
      (xzSourceEquation_regular R t)).symm
        (xzInverse R • connecting (xzAmbient R) (xzSourceEquation R t)
          (localizedTop R (MvPolynomial.X 1)) (xzSourceEquation_regular R t)
            (localizedVolume R (MvPolynomial.X 1))) = _
    rw [← map_smul, localizedExtFrame_symm_connecting]
  · simp only [↓reduceIte]
    rw [xzNativeTransition_generator]
    change -((localizedExtFrame R (MvPolynomial.X 1) (xzSourceEquation R t)
      (xzSourceEquation_regular R t)).symm
        (xzInverse R • connecting (xzAmbient R) (xzSourceEquation R t)
          (localizedTop R (MvPolynomial.X 1)) (xzSourceEquation_regular R t)
            (-localizedVolume R (MvPolynomial.X 1)))) = _
    rw [map_neg, smul_neg, map_neg, neg_neg, ← map_smul,
      localizedExtFrame_symm_connecting]

section LaurentResidue

local instance laurentScalarTower : IsScalarTower R (Polynomial R) (LaurentPolynomial R) :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change LaurentPolynomial.C a = Polynomial.toLaurent (Polynomial.C a)
    simp)

local instance laurentFormallyEtale :
    Algebra.FormallyEtale (Polynomial R) (LaurentPolynomial R) :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (Polynomial.X : Polynomial R))

/-- The actual Kähler module of Laurent polynomials, with its localization coordinate. -/
def laurentDifferentialCoordinate : Ω[LaurentPolynomial R⁄R] ≃ₗ[LaurentPolynomial R]
    LaurentPolynomial R :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (Polynomial R)
    (LaurentPolynomial R)).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (LaurentPolynomial R) _)
        (KaehlerDifferential.polynomialEquiv R) ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid (Polynomial R) (LaurentPolynomial R)
        (LaurentPolynomial R)

theorem laurentDifferentialCoordinate_D_X :
    laurentDifferentialCoordinate R
      (KaehlerDifferential.D R (LaurentPolynomial R) (LaurentPolynomial.T 1)) = 1 := by
  change TensorProduct.AlgebraTensorModule.rid (Polynomial R) (LaurentPolynomial R)
      (LaurentPolynomial R)
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (LaurentPolynomial R) _)
      (KaehlerDifferential.polynomialEquiv R)
        ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R (Polynomial R)
          (LaurentPolynomial R)).symm
          (KaehlerDifferential.D R (LaurentPolynomial R) (LaurentPolynomial.T 1)))) = 1
  rw [show (LaurentPolynomial.T 1 : LaurentPolynomial R) =
      algebraMap (Polynomial R) (LaurentPolynomial R) Polynomial.X from
        Polynomial.toLaurent_X.symm,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    KaehlerDifferential.polynomialEquiv_D, Polynomial.derivative_X,
    TensorProduct.AlgebraTensorModule.rid_tmul, one_smul]

/-- Residue is the coefficient of x⁻¹ in the genuine differential coefficient. -/
def laurentResidue : Ω[LaurentPolynomial R⁄R] →ₗ[R] R where
  toFun ω := (laurentDifferentialCoordinate R ω).coeff (-1)
  map_add' ω η := by
    rw [map_add, AddMonoidAlgebra.coeff_add]
    rfl
  map_smul' a ω := by
    exact congrArg (fun p : LaurentPolynomial R => p.coeff (-1))
      ((laurentDifferentialCoordinate R).toLinearMap.map_smul_of_tower a ω)

def logarithmicDifferential : Ω[LaurentPolynomial R⁄R] :=
  (LaurentPolynomial.T (-1) : LaurentPolynomial R) •
    KaehlerDifferential.D R (LaurentPolynomial R) (LaurentPolynomial.T 1)

@[simp] theorem laurentResidue_logarithmic :
    laurentResidue R (logarithmicDifferential R) = 1 := by
  change (laurentDifferentialCoordinate R (logarithmicDifferential R)).coeff (-1) = 1
  rw [logarithmicDifferential, map_smul, laurentDifferentialCoordinate_D_X,
    smul_eq_mul, mul_one, LaurentPolynomial.T_apply]
  simp only [ite_true]

@[simp] theorem laurentResidue_negative_logarithmic :
    laurentResidue R (-logarithmicDifferential R) = -1 := by
  rw [map_neg, laurentResidue_logarithmic]

/-- The two genuine logarithmic forms have opposite residues in every characteristic. -/
theorem logarithmic_residues_sum :
    laurentResidue R (logarithmicDifferential R) +
      laurentResidue R (-logarithmicDifferential R) = 0 := by
  rw [laurentResidue_logarithmic, laurentResidue_negative_logarithmic, add_neg_cancel]

theorem laurentResidue_polynomial_log (p : Polynomial R) :
    laurentResidue R (Polynomial.toLaurent p • logarithmicDifferential R) = p.coeff 0 := by
  change (laurentDifferentialCoordinate R
    (Polynomial.toLaurent p • logarithmicDifferential R)).coeff (-1) = _
  rw [logarithmicDifferential, map_smul, map_smul, laurentDifferentialCoordinate_D_X,
    smul_eq_mul]
  simp only [smul_eq_mul, mul_one]
  change (Polynomial.toLaurent p * AddMonoidAlgebra.single (-1 : ℤ) (1 : R)).coeff (-1) = _
  rw [AddMonoidAlgebra.coeff_mul_single_apply]
  simp only [mul_one]
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_apply_of_injective Int.ofNat_injective p.toFinsupp.coeff 0

end LaurentResidue

/-- The native hypersurface differential on the actual ambient localization. -/
theorem localizedZEquation_D (c : R) (k : Fin 2) :
    KaehlerDifferential.D R (ambientLocalization R (MvPolynomial.X k))
      (algebraMap (ambientRing R) (ambientLocalization R (MvPolynomial.X k))
        (zEquation R c)) =
      localizedCoordinate R (MvPolynomial.X k) 0 •
        KaehlerDifferential.D R (ambientLocalization R (MvPolynomial.X k))
          (localizedCoordinate R (MvPolynomial.X k) 1) +
      localizedCoordinate R (MvPolynomial.X k) 1 •
        KaehlerDifferential.D R (ambientLocalization R (MvPolynomial.X k))
          (localizedCoordinate R (MvPolynomial.X k) 0) := by
  simp only [zEquation, map_sub, map_mul]
  rw [(KaehlerDifferential.D R _).leibniz]
  have hc : KaehlerDifferential.D R (ambientLocalization R (MvPolynomial.X k))
      (algebraMap (ambientRing R) (ambientLocalization R (MvPolynomial.X k))
        (MvPolynomial.C c)) = 0 := by
    exact (KaehlerDifferential.D R _).map_algebraMap c
  rw [hc, sub_zero]
  rfl

/-- On D(x), the genuine form dx/x is certified by eta wedge df = dx wedge dy. -/
theorem nodeAdjunction_x (c : R) :
    exteriorPower.ιMulti (ambientLocalization R (MvPolynomial.X 0)) 2
      ![(↑((coordinateUnit R 0)⁻¹) : ambientLocalization R (MvPolynomial.X 0)) •
          KaehlerDifferential.D R _ (localizedCoordinate R (MvPolynomial.X 0) 0),
        KaehlerDifferential.D R _
          (algebraMap (ambientRing R) (ambientLocalization R (MvPolynomial.X 0))
            (zEquation R c))] = localizedVolume R (MvPolynomial.X 0) := by
  apply (localizedTopCoordinate R (MvPolynomial.X 0)).injective
  rw [localizedTopCoordinate_volume, localizedTopCoordinate, determinantCoordinate_wedge]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    localizedZEquation_D, map_smul, map_add, localizedBasis_repr_D,
    Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul]
  simp only [show (0 : Fin 2) ≠ 1 from by decide,
    show (1 : Fin 2) ≠ 0 from by decide, ite_false, ite_true, mul_one, mul_zero,
    add_zero, zero_add]
  rw [← coordinateUnit_val, Units.inv_mul]
  ring

/-- On D(y), the sign is forced: -dy/y wedge df is the SAME ambient volume. -/
theorem nodeAdjunction_y (c : R) :
    exteriorPower.ιMulti (ambientLocalization R (MvPolynomial.X 1)) 2
      ![-((↑((coordinateUnit R 1)⁻¹) : ambientLocalization R (MvPolynomial.X 1)) •
          KaehlerDifferential.D R _ (localizedCoordinate R (MvPolynomial.X 1) 1)),
        KaehlerDifferential.D R _
          (algebraMap (ambientRing R) (ambientLocalization R (MvPolynomial.X 1))
            (zEquation R c))] = localizedVolume R (MvPolynomial.X 1) := by
  apply (localizedTopCoordinate R (MvPolynomial.X 1)).injective
  rw [localizedTopCoordinate_volume, localizedTopCoordinate, determinantCoordinate_wedge]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    localizedZEquation_D, map_neg, map_smul, map_add, localizedBasis_repr_D,
    Finsupp.neg_apply, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.single_apply,
    smul_eq_mul]
  simp only [show (0 : Fin 2) ≠ 1 from by decide,
    show (1 : Fin 2) ≠ 0 from by decide, ite_false, ite_true, mul_one, mul_zero,
    neg_zero, add_zero, zero_add, neg_mul]
  rw [← coordinateUnit_val, Units.inv_mul]
  ring

section NativeNode

/-- The actual nodal quotient is the existing XY/(XY) coordinate algebra, with its old labels. -/
def nativeNodeQuotientEquiv :
    quotientRing (ambientRing R) (zEquation R 0) ≃ₐ[R] NodeAlgebra.CoordinateRing R :=
  Ideal.quotientEquivAlg _ _ (zBivariateEquiv R) (by
    rw [relationIdeal, Ideal.map_span, Set.image_singleton]
    change NodeAlgebra.nodeIdeal R = Ideal.span {(zBivariateEquiv R) (zEquation R 0)}
    rw [zBivariateEquiv_equation]
    simp only [map_zero, sub_zero]
    rfl)

@[simp] theorem nativeNodeQuotientEquiv_X_zero :
    nativeNodeQuotientEquiv R (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      NodeAlgebra.xClass R := by
  simp [nativeNodeQuotientEquiv, NodeAlgebra.xClass, NodeAlgebra.innerX]

@[simp] theorem nativeNodeQuotientEquiv_X_one :
    nativeNodeQuotientEquiv R (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
      NodeAlgebra.yClass R := by
  simp [nativeNodeQuotientEquiv, NodeAlgebra.yClass, NodeAlgebra.outerY]

variable [IsDomain R]

/-- These maps are the previously defined two original branch maps, not new branch models. -/
def nativeNodeBranchPolynomialMap (b : Bool) :
    quotientRing (ambientRing R) (zEquation R 0) →+* Polynomial R :=
  (if b then (NodeAlgebra.rightBranch R).toRingHom else
    (NodeAlgebra.leftBranch R).toRingHom).comp (nativeNodeQuotientEquiv R).toRingHom

def nativeNodeOriginMap : quotientRing (ambientRing R) (zEquation R 0) →+* R :=
  (NodeAlgebra.nodeResidue R).toRingHom.comp (nativeNodeQuotientEquiv R).toRingHom

theorem nativeNodeBranch_commonOrigin (b : Bool)
    (a : quotientRing (ambientRing R) (zEquation R 0)) :
    (nativeNodeBranchPolynomialMap R b a).coeff 0 = nativeNodeOriginMap R a := by
  cases b
  · rfl
  · exact (NodeAlgebra.nodeResidue_eq_right R (nativeNodeQuotientEquiv R a)).symm

/-- The coefficient is obtained by inverting a proved stock-native-Ext resolution frame. -/
def nativeNodeCoefficient : zExt R 0 → quotientRing (ambientRing R) (zEquation R 0) :=
  (chartExtFrame R (zEquation R 0) (zEquation_regular R 0)).symm

omit [IsDomain R] in
@[simp] theorem nativeNodeCoefficient_generator :
    nativeNodeCoefficient R (zExtGenerator R 0) = 1 := by
  apply (chartExtFrame R (zEquation R 0) (zEquation_regular R 0)).symm_apply_eq.mpr
  change zExtGenerator R 0 =
    chartExtFrame R (zEquation R 0) (zEquation_regular R 0) (Ideal.Quotient.mk _ 1)
  rw [chartExtFrame_mk, one_smul]
  rfl

/-- Actual native Ext coefficients restrict to the two original branches and genuine Laurent Ω. -/
def nativeNodeBranchForm (b : Bool) (e : zExt R 0) : Ω[LaurentPolynomial R⁄R] :=
  Polynomial.toLaurent
    (nativeNodeBranchPolynomialMap R b (nativeNodeCoefficient R e)) •
      (if b then -logarithmicDifferential R else logarithmicDifferential R)

@[simp] theorem nativeNodeBranchForm_generator (b : Bool) :
    nativeNodeBranchForm R b (zExtGenerator R 0) =
      (if b then -logarithmicDifferential R else logarithmicDifferential R) := by
  rw [nativeNodeBranchForm, nativeNodeCoefficient_generator, map_one, map_one, one_smul]

theorem nativeNodeBranchForm_residue (b : Bool) (e : zExt R 0) :
    laurentResidue R (nativeNodeBranchForm R b e) =
      if b then -nativeNodeOriginMap R (nativeNodeCoefficient R e)
      else nativeNodeOriginMap R (nativeNodeCoefficient R e) := by
  cases b
  · rw [nativeNodeBranchForm]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [laurentResidue_polynomial_log, nativeNodeBranch_commonOrigin]
  · rw [nativeNodeBranchForm]
    simp only [↓reduceIte, smul_neg, map_neg]
    rw [laurentResidue_polynomial_log, nativeNodeBranch_commonOrigin]

/-- Opposite residues follow from the actual common-origin branch equation for every Ext class. -/
theorem nativeNodeBranchForm_residues_sum (e : zExt R 0) :
    laurentResidue R (nativeNodeBranchForm R false e) +
      laurentResidue R (nativeNodeBranchForm R true e) = 0 := by
  rw [nativeNodeBranchForm_residue, nativeNodeBranchForm_residue]
  exact add_neg_cancel _

end NativeNode

end WP.Geometry.ConicNativeExt
