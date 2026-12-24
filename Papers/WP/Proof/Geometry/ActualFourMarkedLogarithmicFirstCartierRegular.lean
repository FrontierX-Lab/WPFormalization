import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicPatchPair

/-! The first fixed logarithmic cut is regular on all nine original
affine charts of the four-marked total family. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry Polynomial
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NodeAlgebra
open scoped BigOperators Polynomial.Bivariate

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private abbrev S := markedBaseRing K

private abbrev firstCoefficient (i j : Fin 3) : nativeRing K j :=
  (Scheme.ΓSpecIso (nativeRing K j)).hom
    ((nativeSectionsIso K j).hom (markedLogLinearCoefficient K
      (complementaryLogPatchForms K i false) j))

private def infinityFirst (b : Bool) (i : Fin 3) : Polynomial (S K) :=
  let t := C (markedParameter K)
  if b then ![t * X - t * X ^ 2, X - t * X ^ 2, -1 - t * X ^ 2 + (t + 1) * X] i
  else ![-1 + t * X, -1 + X, -1 - t * X ^ 2 + (t + 1) * X] i

private def infinityFirstNative (b : Bool) (i : Fin 3) : nativeRing K (activeIndex b) := by
  cases b
  · exact infinityFirst K false i
  · exact infinityFirst K true i

private theorem firstCoefficient_infinity (b : Bool) (i : Fin 3) :
    firstCoefficient K i (activeIndex b) = infinityFirstNative K b i := by
  unfold firstCoefficient
  rw [markedLogLinearCoefficient_native, Fin.sum_univ_three]
  let t := C (markedParameter K)
  let z : Polynomial (S K) := X
  fin_cases i <;> cases b
  · have h : C (-1 : S K) * 1 + C 0 * (t * z ^ 2) + t * z = -1 + t * z := by simp
    exact h
  · have h : C (-1 : S K) * (t * z ^ 2) + C 0 * 1 + t * z = t * z - t * z ^ 2 := by
      calc
        _ = -(t * z ^ 2) + t * z := by simp
        _ = _ := by ring
    exact h
  · have h : C (-1 : S K) * 1 + C 0 * (t * z ^ 2) + C 1 * z = -1 + z := by simp
    exact h
  · have h : C (-1 : S K) * (t * z ^ 2) + C 0 * 1 + C 1 * z = z - t * z ^ 2 := by
      calc
        _ = -(t * z ^ 2) + z := by simp
        _ = _ := by ring
    exact h
  · have h : C (-1 : S K) * 1 + C (-1) * (t * z ^ 2) + C (markedParameter K + 1) * z =
        -1 - t * z ^ 2 + (t + 1) * z := by
      calc
        _ = -1 + -(t * z ^ 2) + (t + 1) * z := by simp [t]
        _ = _ := by ring
    exact h
  · have h : C (-1 : S K) * (t * z ^ 2) + C (-1) * 1 + C (markedParameter K + 1) * z =
        -1 - t * z ^ 2 + (t + 1) * z := by
      calc
        _ = -(t * z ^ 2) + -1 + (t + 1) * z := by simp [t]
        _ = _ := by ring
    exact h

private theorem firstParameter_ne_zero : markedParameter K ≠ 0 := by
  have hd : (X - 1 : Polynomial K) ≠ 0 := by
    simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1 : K)
  let f := algebraMap (Polynomial K) (S K)
  have hf : Function.Injective f := IsLocalization.injective (S K)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  intro h
  exact X_ne_zero (hf (h.trans (map_zero f).symm))

private theorem infinityFirst_ne_zero (b : Bool) (i : Fin 3) : infinityFirst K b i ≠ 0 := by
  intro h
  cases b
  · have he := congrArg (Polynomial.eval (0 : S K)) h
    fin_cases i <;> simp [infinityFirst] at he
  · fin_cases i
    · have he := congrArg (fun p : Polynomial (S K) => p.coeff 1) h
      apply firstParameter_ne_zero K
      simpa [infinityFirst, coeff_C_mul_X, coeff_C_mul_X_pow] using he
    · have he := congrArg (fun p : Polynomial (S K) => p.coeff 1) h
      simp [infinityFirst] at he
    · have he := congrArg (Polynomial.eval (0 : S K)) h
      simp [infinityFirst] at he

private theorem markedZDenominator_ne_zero :
    (NodeSmoothing.parameterMap K X - 1 : Polynomial (Polynomial K)) ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval (0 : Polynomial K)) h
  simp [NodeSmoothing.parameterMap_X, innerX, outerY] at he

private theorem markedZ_x_ne_zero : zCoordinate K 0 ≠ 0 := by
  let f := algebraMap (Polynomial (Polynomial K)) (markedZRing K)
  have hf : Function.Injective f := IsLocalization.injective (markedZRing K)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (markedZDenominator_ne_zero K))
  intro h
  have hz : (innerX K : Polynomial (Polynomial K)) = 0 := hf (h.trans (map_zero f).symm)
  exact (C_ne_zero.mpr X_ne_zero) hz

private theorem markedZ_coordinate_sub_one_ne_zero (j : Fin 2) : zCoordinate K j - 1 ≠ 0 := by
  let f := algebraMap (Polynomial (Polynomial K)) (markedZRing K)
  have hf : Function.Injective f := IsLocalization.injective (markedZRing K)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (markedZDenominator_ne_zero K))
  intro h
  fin_cases j
  · change f (innerX K) - 1 = 0 at h
    rw [← map_one f, ← map_sub, ← map_zero f] at h
    have he := hf h
    change C (X : Polynomial K) - 1 = 0 at he
    rw [← map_one C, ← map_sub] at he
    apply (Polynomial.X_sub_C_ne_zero (1 : K))
    simpa only [map_one] using (C_eq_zero.mp he)
  · change f (outerY K) - 1 = 0 at h
    rw [← map_one f, ← map_sub, ← map_zero f] at h
    have he := hf h
    exact (Polynomial.X_sub_C_ne_zero (1 : Polynomial K)) (by simpa [outerY] using he)

private theorem firstCoefficient_Z_ne_zero (i : Fin 3) : firstCoefficient K i 2 ≠ 0 := by
  let x := zCoordinate K 0
  let y := zCoordinate K 1
  let : IsDomain (markedZRing K) := Localization.Away.isDomain (markedZDenominator_ne_zero K)
  unfold firstCoefficient
  rw [complementaryLogPatchForms_native_Z]
  fin_cases i
  · change x * (y - 1) ≠ 0
    exact mul_ne_zero (markedZ_x_ne_zero K) (markedZ_coordinate_sub_one_ne_zero K 1)
  · change 1 - x ≠ 0
    rw [← neg_sub]
    exact neg_ne_zero.mpr (markedZ_coordinate_sub_one_ne_zero K 0)
  · change x * y + 1 - x - y ≠ 0
    rw [show x * y + 1 - x - y = (x - 1) * (y - 1) by ring]
    exact mul_ne_zero (markedZ_coordinate_sub_one_ne_zero K 0)
      (markedZ_coordinate_sub_one_ne_zero K 1)

/-- The genuine first coefficient of the global plane cut is a
non-zero-divisor in every original affine chart. -/
theorem firstLogarithmicCartierCoefficient_regular (i j : Fin 3) :
    IsRegular (firstCoefficient K i j) := by
  fin_cases j
  · change IsRegular (firstCoefficient K i (activeIndex false))
    rw [firstCoefficient_infinity]
    change IsRegular (infinityFirst K false i)
    exact IsRegular.of_ne_zero (infinityFirst_ne_zero K false i)
  · change IsRegular (firstCoefficient K i (activeIndex true))
    rw [firstCoefficient_infinity]
    change IsRegular (infinityFirst K true i)
    exact IsRegular.of_ne_zero (infinityFirst_ne_zero K true i)
  · change IsRegular (firstCoefficient K i 2 : markedZRing K)
    let : IsDomain (markedZRing K) := Localization.Away.isDomain (markedZDenominator_ne_zero K)
    exact IsRegular.of_ne_zero (R := markedZRing K) (firstCoefficient_Z_ne_zero K i)

end WP.Geometry.GlobalConormal
