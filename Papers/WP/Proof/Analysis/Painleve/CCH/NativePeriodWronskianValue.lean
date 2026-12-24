import Papers.WP.Proof.Analysis.Painleve.CCH.NativePeriodWronskianConstant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The actual Wronskian value and invertible first-jet matrix. This is not
an identification of paper contours or an integer homology-period basis. -/
noncomputable section
namespace WP.Analysis.PainleveNativePeriodBasis
open Complex Set Filter Matrix
open PainleveNativeLowerContour PainleveNativeSmallCircle
open scoped Topology Matrix

theorem actualPeriodWronskian_imaginary_limit :
    Tendsto (fun t : ℝ => actualPeriodWronskian ((t : ℂ) * I)) (𝓝[>] (0 : ℝ))
      (𝓝 (-24 * (Real.pi : ℂ) * I / 5)) := by
  have hh := (nativeLowerContourPeriod_imaginary_zero_limit_value.mul
    nativeSmallPeriod_deriv_imaginary_limit).sub nativePeriod_deriv_times_small_imaginary_limit
  convert hh using 1
  · rfl
  · ring

theorem actualPeriodWronskian_value {s : ℂ} (hs : s ∈ lowerContourDomain) :
    actualPeriodWronskian s = -24 * (Real.pi : ℂ) * I / 5 := by
  have he : ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ),
      actualPeriodWronskian ((t : ℂ) * I) = actualPeriodWronskian s := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 6 by norm_num)] with t ht
    exact actualPeriodWronskian_constant (nativeImaginaryEnergy_mem ht.1 ht.2) hs
  have hc : Tendsto (fun t : ℝ => actualPeriodWronskian ((t : ℂ) * I))
      (𝓝[>] (0 : ℝ)) (𝓝 (actualPeriodWronskian s)) :=
    tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hc actualPeriodWronskian_imaginary_limit

lemma actualPeriodWronskian_constant_ne_zero : (-24 * (Real.pi : ℂ) * I / 5 : ℂ) ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero) (by norm_num)

theorem actualPeriodWronskian_ne_zero {s : ℂ} (hs : s ∈ lowerContourDomain) :
    actualPeriodWronskian s ≠ 0 := by
  rw [actualPeriodWronskian_value hs]
  exact actualPeriodWronskian_constant_ne_zero

def actualPeriodJetMatrix (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![nativeLowerContourPeriod s, nativeSmallCirclePeriod s;
    deriv nativeLowerContourPeriod s, deriv nativeSmallCirclePeriod s]

lemma actualPeriodJetMatrix_det (s : ℂ) :
    (actualPeriodJetMatrix s).det = actualPeriodWronskian s := by
  simp only [Matrix.det_fin_two, actualPeriodJetMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold actualPeriodWronskian
  ring

theorem actualPeriodJetMatrix_det_value {s : ℂ} (hs : s ∈ lowerContourDomain) :
    (actualPeriodJetMatrix s).det = -24 * (Real.pi : ℂ) * I / 5 := by
  rw [actualPeriodJetMatrix_det, actualPeriodWronskian_value hs]

theorem actualPeriodJetMatrix_isUnit {s : ℂ} (hs : s ∈ lowerContourDomain) :
    IsUnit (actualPeriodJetMatrix s) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (by
      rw [actualPeriodJetMatrix_det]
      exact actualPeriodWronskian_ne_zero hs))

theorem actualPeriodJetMatrix_inverse_left {s : ℂ} (hs : s ∈ lowerContourDomain) :
    (actualPeriodJetMatrix s)⁻¹ * actualPeriodJetMatrix s = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (actualPeriodJetMatrix_isUnit hs))

theorem actualPeriodJetMatrix_inverse_right {s : ℂ} (hs : s ∈ lowerContourDomain) :
    actualPeriodJetMatrix s * (actualPeriodJetMatrix s)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (actualPeriodJetMatrix_isUnit hs))

theorem actualPeriodJetMatrix_mulVec_injective {s : ℂ} (hs : s ∈ lowerContourDomain) :
    Function.Injective (actualPeriodJetMatrix s).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr (actualPeriodJetMatrix_isUnit hs)

end WP.Analysis.PainleveNativePeriodBasis
