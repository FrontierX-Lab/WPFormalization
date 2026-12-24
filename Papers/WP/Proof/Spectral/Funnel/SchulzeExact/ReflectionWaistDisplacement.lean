import Papers.WP.Proof.Spectral.Funnel.SchulzeReflection.Distances
import Papers.WP.Proof.Spectral.Funnel.PingPong.ParabolicComplexAction

/-! The third reflecting circle gives the exact original displacement
used to cap the retained normalized reflection cells. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.SchulzeReflection WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel.Axial

/-- The actual positive or pinched waist generator has a fixed algebraic
displacement expression in the normalized physical coordinates. -/
theorem reflection_waist_cosh_displacement (s : ℝ) (z : ℍ) :
    let R := radius s
    let u := 1-2*R
    let g := parabolicA 2 * parabolicB (lowerParameter s)
    2*(Real.cosh (dist z (g • z))-1) =
      (‖((z : ℂ)-1)^2 - (u : ℂ)‖ / (R*z.im))^2 := by
  dsimp only
  let R := radius s
  let w := lowerParameter s
  let u := 1-2*R
  let g := parabolicA 2 * parabolicB w
  let d : ℂ := 1 - (w : ℂ)*(z : ℂ)
  have hw : 0 < w := lowerParameter_pos s
  have hR : 0 < R := radius_pos s
  have hwr : w*R = 1 := lowerParameter_mul_radius s
  have hRinv : R = w⁻¹ := by rw [← show R⁻¹ = w from radius_inv s,inv_inv]
  have hd : d ≠ 0 := by
    intro h
    have h' := congrArg Complex.im h
    simp only [d,Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      UpperHalfPlane.coe_im,UpperHalfPlane.coe_re,zero_mul,add_zero,zero_add,sub_zero,zero_sub,
      Complex.zero_im] at h'
    linarith [mul_pos hw z.im_pos]
  have hZ : ((g • z : ℍ) : ℂ) = (z : ℂ)/d + 2 := by
    rw [show g = parabolicA 2 * parabolicB w from rfl,mul_smul,
      parabolicA_coe_smul,parabolicB_coe_smul,show ((2:ℝ):ℂ) = 2 by norm_num]
  have hY : (g • z).im = z.im / Complex.normSq d := by
    change (((g • z : ℍ) : ℂ)).im = _
    rw [hZ,Complex.add_im,show (2:ℂ).im = 0 by norm_num,add_zero,Complex.div_im]
    congr 1
    simp only [d,Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      UpperHalfPlane.coe_im,UpperHalfPlane.coe_re,zero_mul,add_zero,zero_add,zero_sub,Complex.sub_re,
      Complex.one_re,Complex.mul_re,sub_zero]
    ring
  have hDiff : (z : ℂ) - ((g • z : ℍ) : ℂ) =
      (-(w : ℂ) * (((z : ℂ)-1)^2 - (u : ℂ))) / d := by
    rw [hZ,eq_div_iff hd,sub_mul,add_mul,div_mul_cancel₀ _ hd]
    unfold d u
    rw [hRinv]
    push_cast
    have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
    field_simp [hwC]
    <;> ring
  have hDen : Complex.normSq d ≠ 0 := (Complex.normSq_pos.mpr hd).ne'
  have hNorm (x : ℂ) : Complex.normSq (-(w : ℂ)*x) = w^2*‖x‖^2 := by
    rw [← Complex.sq_norm,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,mul_pow]
  change 2 * (Real.cosh (dist z (g • z)) - 1) = _
  rw [UpperHalfPlane.cosh_dist,dist_eq_norm,Complex.sq_norm,hDiff,hY,Complex.normSq_div,hNorm]
  change 2*(1+w^2*‖((z : ℂ)-1)^2-(u : ℂ)‖^2/Complex.normSq d/
    (2*z.im*(z.im/Complex.normSq d))-1) = (‖((z : ℂ)-1)^2-(u : ℂ)‖/(R*z.im))^2
  rw [hRinv]
  field_simp [hDen,z.im_ne_zero,hw.ne']
  ring

end WP.V5.Spectral.SchulzeExact
