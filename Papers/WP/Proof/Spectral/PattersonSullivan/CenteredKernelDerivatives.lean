import Papers.WP.Proof.Spectral.PattersonSullivan.CenterRadialKernel
import Papers.WP.Proof.Spectral.PattersonSullivan.RadialCoordinateBounds

/-! Uniform first and second derivative estimates for the exact radial
summands, in the same physical plane coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open ContinuousLinearMap
open scoped UpperHalfPlane

namespace WP.V5.Spectral.PattersonSullivan

def kernelFirstCoefficient (s : ℝ) (z : ℂ) : ℝ :=
  -s * (coshRadius z)^(-s-1)

def kernelSecondCoefficient (s : ℝ) (z : ℂ) : ℝ :=
  s*(s+1) * (coshRadius z)^(-s-2)

def kernelGradient (s : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  kernelFirstCoefficient s z • radialGradient z

def kernelHessian (s : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  kernelFirstCoefficient s z • radialHessian z +
    (kernelSecondCoefficient s z • radialGradient z).smulRight (radialGradient z)

theorem coshPoincareKernel_hasFDerivAt (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (coshPoincareKernel s) (kernelGradient s z) z :=
  (hasDerivAt_poincare_rpow s (coshRadius_pos hz)).comp_hasFDerivAt z (hasFDerivAt_coshRadius hz.ne')

theorem kernelGradient_hasFDerivAt (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (kernelGradient s) (kernelHessian s z) z :=
  ((hasDerivAt_poincare_rpow_derivative s (coshRadius_pos hz)).comp_hasFDerivAt z
    (hasFDerivAt_coshRadius hz.ne')).smul (radialGradient_hasFDerivAt hz.ne')

theorem norm_kernelGradient_bound {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : 0 < z.im) :
    ‖kernelGradient s z‖ ≤ 2*s*coshPoincareKernel s z/z.im := by
  let T := coshRadius z
  have hT := coshRadius_pos hz
  have hP : 0 ≤ T^(-s-1) := Real.rpow_nonneg hT.le _
  have hFactor : ‖kernelFirstCoefficient s z‖ = s*T^(-s-1) := by
    change ‖-s*T^(-s-1)‖ = _
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hs,abs_of_nonneg hP]
  have hMul : T^(-s-1)*T = T^(-s) := by rw [Real.rpow_sub hT,Real.rpow_one,div_mul_cancel₀ _ hT.ne']
  unfold kernelGradient
  rw [norm_smul,hFactor]
  calc
    _ ≤ (s*T^(-s-1))*(2*T/z.im) := mul_le_mul_of_nonneg_left (norm_radialGradient_bound hz)
      (mul_nonneg hs hP)
    _ = _ := by
      change _ = 2*s*T^(-s)/z.im
      rw [← hMul]
      ring

theorem norm_kernelHessian_bound {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : 0 < z.im) :
    ‖kernelHessian s z‖ ≤ (6*s+4*s*(s+1))*coshPoincareKernel s z/z.im^2 := by
  let T := coshRadius z
  have hT := coshRadius_pos hz
  have hP₁ : 0 ≤ T^(-s-1) := Real.rpow_nonneg hT.le _
  have hP₂ : 0 ≤ T^(-s-2) := Real.rpow_nonneg hT.le _
  have hA : 0 ≤ s*T^(-s-1) := mul_nonneg hs hP₁
  have hB : 0 ≤ s*(s+1)*T^(-s-2) := mul_nonneg (mul_nonneg hs (by linarith)) hP₂
  have hFactor₁ : ‖kernelFirstCoefficient s z‖ = s*T^(-s-1) := by
    change ‖-s*T^(-s-1)‖ = _
    rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg hs,abs_of_nonneg hP₁]
  have hFactor₂ : ‖kernelSecondCoefficient s z‖ = s*(s+1)*T^(-s-2) :=
    Real.norm_of_nonneg hB
  have hMul₁ : T^(-s-1)*T = T^(-s) := by rw [Real.rpow_sub hT,Real.rpow_one,div_mul_cancel₀ _ hT.ne']
  have hMul₂ : T^(-s-2)*T^2 = T^(-s) := by
    rw [Real.rpow_sub hT,show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_mul_cancel₀ _ (pow_ne_zero 2 hT.ne')]
  have hGrad : ‖radialGradient z‖^2 ≤ (2*T/z.im)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_radialGradient_bound hz) _
  unfold kernelHessian
  calc
    _ ≤ ‖kernelFirstCoefficient s z • radialHessian z‖ +
        ‖(kernelSecondCoefficient s z • radialGradient z).smulRight (radialGradient z)‖ :=
      norm_add_le _ _
    _ = (s*T^(-s-1))*‖radialHessian z‖ + (s*(s+1)*T^(-s-2))*‖radialGradient z‖^2 := by
      rw [norm_smulRight_apply,norm_smul,norm_smul,hFactor₁,hFactor₂]
      ring
    _ ≤ (s*T^(-s-1))*(6*T/z.im^2) + (s*(s+1)*T^(-s-2))*(2*T/z.im)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_radialHessian_bound hz) hA)
        (mul_le_mul_of_nonneg_left hGrad hB)
    _ = _ := by
      change _ = (6*s+4*s*(s+1))*T^(-s)/z.im^2
      calc
        _ = (6*s*(T^(-s-1)*T) + 4*s*(s+1)*(T^(-s-2)*T^2))/z.im^2 := by
          field_simp [hz.ne']
          <;> ring
        _ = _ := by rw [hMul₁,hMul₂]; ring

theorem centerNormalize_hasFDerivAt (p : ℍ) (z : ℂ) :
    HasFDerivAt (centerNormalize p) (p.im⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const (p.re:ℂ)).const_smul p.im⁻¹
  have hFun : (p.im⁻¹ • (fun w : ℂ => id w - (p.re : ℂ))) = centerNormalize p := by
    funext w
    change p.im⁻¹ • (w - (p.re : ℂ)) = (↑p.im)⁻¹ * (w - (p.re : ℂ))
    rw [Complex.real_smul,Complex.ofReal_inv]
  rw [hFun] at h
  exact h

def centeredGradient (p : ℍ) (s : ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ :=
  p.im⁻¹ • kernelGradient s (centerNormalize p z)

def centeredHessian (p : ℍ) (s : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (p.im⁻¹)^2 • kernelHessian s (centerNormalize p z)

theorem centeredKernel_hasFDerivAt (p : ℍ) (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (centeredKernel p s) (centeredGradient p s z) z := by
  have h := (coshPoincareKernel_hasFDerivAt s (centerNormalize_mem p hz)).comp z
    (centerNormalize_hasFDerivAt p z)
  have hMap : centeredGradient p s z =
      (kernelGradient s (centerNormalize p z)).comp (p.im⁻¹ • ContinuousLinearMap.id ℝ ℂ) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [centeredGradient]
  rw [hMap]
  exact h

theorem centeredGradient_hasFDerivAt (p : ℍ) (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (centeredGradient p s) (centeredHessian p s z) z := by
  have h := ((kernelGradient_hasFDerivAt s (centerNormalize_mem p hz)).comp z
    (centerNormalize_hasFDerivAt p z)).const_smul p.im⁻¹
  have hMap : centeredHessian p s z = p.im⁻¹ •
      (kernelHessian s (centerNormalize p z)).comp (p.im⁻¹ • ContinuousLinearMap.id ℝ ℂ) := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp [centeredHessian,pow_two,mul_assoc]
  rw [hMap]
  exact h

theorem norm_centeredGradient_bound (p : ℍ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : 0 < z.im) :
    ‖centeredGradient p s z‖ ≤ 2*s*centeredKernel p s z/z.im := by
  rw [centeredGradient,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.im_pos.le)]
  calc
    _ ≤ p.im⁻¹ * (2*s*coshPoincareKernel s (centerNormalize p z)/(centerNormalize p z).im) :=
      mul_le_mul_of_nonneg_left (norm_kernelGradient_bound hs (centerNormalize_mem p hz))
        (inv_nonneg.mpr p.im_pos.le)
    _ = _ := by
      rw [centerNormalize_im,centeredKernel]
      field_simp [p.im_pos.ne',hz.ne']

theorem norm_centeredHessian_bound (p : ℍ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : 0 < z.im) :
    ‖centeredHessian p s z‖ ≤ (6*s+4*s*(s+1))*centeredKernel p s z/z.im^2 := by
  rw [centeredHessian,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ (p.im⁻¹)^2 *
        ((6*s+4*s*(s+1))*coshPoincareKernel s (centerNormalize p z)/(centerNormalize p z).im^2) :=
      mul_le_mul_of_nonneg_left (norm_kernelHessian_bound hs (centerNormalize_mem p hz)) (sq_nonneg _)
    _ = _ := by
      rw [centerNormalize_im,centeredKernel]
      field_simp [p.im_pos.ne',hz.ne']

#print axioms centeredGradient_hasFDerivAt
#print axioms norm_centeredHessian_bound

end WP.V5.Spectral.PattersonSullivan
