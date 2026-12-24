import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.StablePinchingAreaChart
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingUpperTriangularFrame

/-! The stable chart is the actual isometric Fermi chart in the
normalization whose deck generator has unit-width cusp limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Matrix

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar

/-- The actual Möbius normalization `w ↦ (w-1)/c`. -/
def pinchingFermiAffineFrame (c : ℝ) (hc : 0 < c) : SL(2, ℝ) :=
  let s := Real.sqrt c
  ⟨!![s⁻¹,-s⁻¹;0,s],by
    rw [Matrix.det_fin_two]
    change s⁻¹*s-(-s⁻¹)*0=1
    rw [mul_zero,sub_zero,inv_mul_cancel₀ (Real.sqrt_pos.mpr hc).ne']⟩

theorem pinching_fermi_affine_frame_action (c : ℝ) (hc : 0 < c) (z : ℍ) :
    ((pinchingFermiAffineFrame c hc • z : ℍ) : ℂ) = ((z : ℂ)-1)/(c : ℂ) := by
  let s := Real.sqrt c
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  have hs2 : s^2 = c := Real.sq_sqrt hc.le
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change (((s⁻¹ : ℝ) : ℂ) * (z : ℂ) + ((-s⁻¹ : ℝ) : ℂ)) /
    (0 * (z : ℂ) + (s : ℂ)) = ((z : ℂ)-1)/(c : ℂ)
  simp only [zero_mul,zero_add,Complex.ofReal_inv,Complex.ofReal_neg]
  rw [← hs2, Complex.ofReal_pow]
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
  <;> ring

/-- On the retained side at positive waist, the stable compact chart is
literally the standard physical Fermi point under the actual affine SL frame. -/
theorem stable_pinching_area_point_eq_fermi (ℓ a t : ℝ) (hℓ : 0 < ℓ) (ha : 0 < a) :
    let c := 2*Real.sinh (ℓ/2)
    let hc : 0 < c := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
    stablePinchingAreaPoint ℓ a t hℓ.le ha =
      pinchingFermiAffineFrame c hc • fermiPoint (Real.arsinh (a/ℓ)) (ℓ*t) := by
  dsimp only
  let c := 2*Real.sinh (ℓ/2)
  let hc : 0 < c := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
  let q := Real.sqrt (ℓ^2+a^2)
  let r := Real.arsinh (a/ℓ)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq2 : q^2 = ℓ^2+a^2 := Real.sq_sqrt (by positivity)
  have hS : Real.sinh r = a/ℓ := Real.sinh_arsinh _
  have hC : Real.cosh r = q/ℓ := by
    apply (sq_eq_sq₀ (Real.cosh_pos r).le (by positivity : 0 ≤ q/ℓ)).mp
    rw [show Real.cosh r ^ 2 = 1 + Real.sinh r ^ 2 by
      linarith only [Real.cosh_sq_sub_sinh_sq r],hS,div_pow,div_pow,hq2]
    field_simp [hℓ.ne']
  apply UpperHalfPlane.ext
  change stablePinchingAreaChart ℓ a t = ((pinchingFermiAffineFrame c hc • fermiPoint r (ℓ*t) : ℍ) : ℂ)
  rw [pinching_fermi_affine_frame_action c hc,stable_pinching_area_chart_positive _ _ _ hℓ ha]
  have hReal (z : ℂ) : (z / (c : ℂ)).re = z.re/c := by
    rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero,← div_eq_mul_inv]
  have hImag (z : ℂ) : (z / (c : ℂ)).im = z.im/c := by
    rw [div_eq_mul_inv,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,zero_add,← div_eq_mul_inv]
  apply Complex.ext
  · rw [hReal,Complex.sub_re,Complex.one_re]
    change (Real.exp (ℓ*t)*a/q-1)/c = (Real.exp (ℓ*t)*Real.sinh r/Real.cosh r-1)/c
    rw [hS,hC]
    field_simp [hℓ.ne',hq.ne',hc.ne']
  · rw [hImag,Complex.sub_im,Complex.one_im,sub_zero]
    change Real.exp (ℓ*t)*ℓ/(c*q) = (Real.exp (ℓ*t)/Real.cosh r)/c
    rw [hC]
    field_simp [hℓ.ne',hq.ne',hc.ne']
    <;> ring

/-- The moving normalized generator advances the same unit angular
period across the positive cylinder and at its original cusp limit. -/
theorem stable_pinching_deck_period (ℓ a t : ℝ) (hℓ : 0 ≤ ℓ) (ha : 0 < a) :
    pinchingUpperTriangularDeck (Real.exp (ℓ/2)) (Real.exp_ne_zero _) •
      stablePinchingAreaPoint ℓ a t hℓ ha = stablePinchingAreaPoint ℓ a (t+1) hℓ ha := by
  apply UpperHalfPlane.ext
  rw [pinching_upper_triangular_deck_action]
  change ((Real.exp (ℓ/2) : ℝ) : ℂ)^2 * stablePinchingAreaChart ℓ a t +
    (Real.exp (ℓ/2) : ℝ) = stablePinchingAreaChart ℓ a (t+1)
  have hExp : Real.exp (ℓ/2)^2 = Real.exp ℓ := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [← Complex.ofReal_pow,hExp]
  rcases hℓ.eq_or_lt with h | h
  · rw [← h,stable_pinching_area_chart_zero _ _ ha,stable_pinching_area_chart_zero _ _ ha]
    apply Complex.ext <;> simp
  · let c := 2*Real.sinh (ℓ/2)
    let q := Real.sqrt (ℓ^2+a^2)
    have hc : 0 < c := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
    have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
    have hE : Real.exp (ℓ*(t+1)) = Real.exp ℓ * Real.exp (ℓ*t) := by
      rw [show ℓ*(t+1)=ℓ+ℓ*t by ring,Real.exp_add]
    have hScale : Real.exp ℓ - 1 = Real.exp (ℓ/2)*c := by
      dsimp only [c]
      rw [Real.sinh_eq]
      have h₁ : Real.exp (ℓ/2)*Real.exp (ℓ/2) = Real.exp ℓ := by simpa only [pow_two] using hExp
      have h₂ : Real.exp (ℓ/2)*Real.exp (-(ℓ/2)) = 1 := by
        rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
      linear_combination -h₁ + h₂
    rw [stable_pinching_area_chart_positive _ _ _ h ha,stable_pinching_area_chart_positive _ _ _ h ha]
    apply Complex.ext
    · simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      change Real.exp ℓ*((Real.exp (ℓ*t)*a/q-1)/c)+Real.exp (ℓ/2) =
        (Real.exp (ℓ*(t+1))*a/q-1)/c
      rw [hE]
      field_simp [hc.ne',hq.ne']
      linear_combination -q*hScale
    · simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      change Real.exp ℓ*(Real.exp (ℓ*t)*ℓ/(c*q)) = Real.exp (ℓ*(t+1))*ℓ/(c*q)
      rw [hE]
      ring

end WP.V5.Spectral.SchulzeExact
