import Papers.WP.Proof.Spectral.PattersonSullivan.CoshRadialKernel
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Relative derivative bounds for the fixed cosh coordinate. The constants
depend on the physical height and stay uniform in a moving radial center. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open ContinuousLinearMap

namespace WP.V5.Spectral.PattersonSullivan

private theorem norm_reCLM_le_one : ‖Complex.reCLM‖ ≤ 1 := by
  apply Complex.reCLM.opNorm_le_bound zero_le_one
  intro z
  simpa only [Complex.reCLM_apply,Real.norm_eq_abs,one_mul] using Complex.abs_re_le_norm z

private theorem norm_imCLM_le_one : ‖Complex.imCLM‖ ≤ 1 := by
  apply Complex.imCLM.opNorm_le_bound zero_le_one
  intro z
  simpa only [Complex.imCLM_apply,Real.norm_eq_abs,one_mul] using Complex.abs_im_le_norm z

theorem radialGradient_component_bounds {z : ℂ} (hz : 0 < z.im) :
    |radialX z| ≤ coshRadius z / z.im ∧ |radialY z| ≤ coshRadius z / z.im := by
  have hH := coshRadius_pos hz
  have hSq := radialGradient_squared hz.ne'
  have hx : z.im^2 * (radialX z)^2 ≤ (coshRadius z)^2 := by
    nlinarith only [hSq,mul_nonneg (sq_nonneg z.im) (sq_nonneg (radialY z))]
  have hy : z.im^2 * (radialY z)^2 ≤ (coshRadius z)^2 := by
    nlinarith only [hSq,mul_nonneg (sq_nonneg z.im) (sq_nonneg (radialX z))]
  have hBound (u : ℝ) (hu : z.im^2 * u^2 ≤ (coshRadius z)^2) :
      |u| ≤ coshRadius z/z.im := by
    apply (le_div_iff₀ hz).2
    apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) hz.le) hH.le).1
    simpa only [mul_pow,sq_abs,mul_comm] using hu
  exact ⟨hBound _ hx,hBound _ hy⟩

private theorem norm_weighted_coordinate {a b : ℝ} :
    ‖a • Complex.reCLM + b • Complex.imCLM‖ ≤ |a|+|b| := by
  calc
    _ ≤ ‖a • Complex.reCLM‖ + ‖b • Complex.imCLM‖ := norm_add_le _ _
    _ = |a| * ‖Complex.reCLM‖ + |b| * ‖Complex.imCLM‖ := by rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    _ ≤ |a| * 1+|b| * 1 := add_le_add
      (mul_le_mul_of_nonneg_left norm_reCLM_le_one (abs_nonneg _))
      (mul_le_mul_of_nonneg_left norm_imCLM_le_one (abs_nonneg _))
    _ = _ := by simp

theorem norm_radialGradient_bound {z : ℂ} (hz : 0 < z.im) :
    ‖radialGradient z‖ ≤ 2*coshRadius z/z.im := by
  have h := radialGradient_component_bounds hz
  calc
    _ ≤ |radialX z|+|radialY z| := norm_weighted_coordinate
    _ ≤ coshRadius z/z.im + coshRadius z/z.im := add_le_add h.1 h.2
    _ = _ := by ring

private theorem radialHessian_component_bounds {z : ℂ} (hz : 0 < z.im) :
    |radialXX z| ≤ 2*coshRadius z/z.im^2 ∧
      |radialXY z| ≤ coshRadius z/z.im^2 ∧ |radialYY z| ≤ 2*coshRadius z/z.im^2 := by
  have hH := coshRadius_pos hz
  have hz₂ := sq_pos_of_pos hz
  have hz₃ : 0 < z.im^3 := pow_pos hz _
  have hX := (radialGradient_component_bounds hz).1
  constructor
  · unfold radialXX
    rw [abs_of_pos (inv_pos.mpr hz)]
    apply (le_div_iff₀ hz₂).2
    have he : z.im⁻¹*z.im^2 = z.im := by field_simp [hz.ne']
    rw [he]
    unfold coshRadius
    have h : 0 ≤ (z.re^2+1)/(2*z.im) := by positivity
    linarith
  constructor
  · unfold radialXY
    rw [abs_div,abs_neg,abs_of_pos hz₂]
    have h := (le_div_iff₀ hz).1 hX
    change |z.re/z.im| * z.im ≤ coshRadius z at h
    rw [abs_div,abs_of_pos hz,div_mul_cancel₀ _ hz.ne'] at h
    exact div_le_div_of_nonneg_right h hz₂.le
  · unfold radialYY
    rw [abs_of_nonneg (div_nonneg (by positivity) hz₃.le)]
    have he : ((z.re^2+1)/z.im^3)*z.im^2 = (z.re^2+1)/z.im := by
      field_simp [hz.ne']
    apply (le_div_iff₀ hz₂).2
    rw [he]
    unfold coshRadius
    have hHalf : (z.re^2+1)/z.im = 2*((z.re^2+1)/(2*z.im)) := by
      field_simp [hz.ne']
    rw [hHalf]
    linarith

theorem norm_radialHessian_bound {z : ℂ} (hz : 0 < z.im) :
    ‖radialHessian z‖ ≤ 6*coshRadius z/z.im^2 := by
  have h := radialHessian_component_bounds hz
  unfold radialHessian
  calc
    _ ≤ ‖(radialXX z • Complex.reCLM + radialXY z • Complex.imCLM).smulRight Complex.reCLM‖ +
        ‖(radialXY z • Complex.reCLM + radialYY z • Complex.imCLM).smulRight Complex.imCLM‖ := norm_add_le _ _
    _ = ‖radialXX z • Complex.reCLM + radialXY z • Complex.imCLM‖ * ‖Complex.reCLM‖ +
        ‖radialXY z • Complex.reCLM + radialYY z • Complex.imCLM‖ * ‖Complex.imCLM‖ := by
      rw [norm_smulRight_apply,norm_smulRight_apply]
    _ ≤ (|radialXX z|+|radialXY z|)*1 + (|radialXY z|+|radialYY z|)*1 :=
      add_le_add (mul_le_mul norm_weighted_coordinate norm_reCLM_le_one (norm_nonneg _) (by positivity))
        (mul_le_mul norm_weighted_coordinate norm_imCLM_le_one (norm_nonneg _) (by positivity))
    _ ≤ (2*coshRadius z/z.im^2+coshRadius z/z.im^2) +
        (coshRadius z/z.im^2+2*coshRadius z/z.im^2) := by
      simp only [mul_one]
      exact add_le_add (add_le_add h.1 h.2.1) (add_le_add h.2.1 h.2.2)
    _ = _ := by ring

#print axioms norm_radialGradient_bound
#print axioms norm_radialHessian_bound

end WP.V5.Spectral.PattersonSullivan
