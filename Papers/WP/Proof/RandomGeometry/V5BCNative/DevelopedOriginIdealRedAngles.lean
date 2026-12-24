import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcEndpointArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedRay

/-! A finite ideal endpoint of a physical red ray is the corresponding
endpoint of the actual circle, with its signed angular area value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC

/-- A finite point on the actual height bisector lies on its red circle. -/
theorem redArc_circle_eq_of_actual_height_tie (A : SL(2,ℝ))
    (hA : A 1 0 ≠ 0) (z : ℍ) (h : (A • z).im = z.im) :
    (z.re-redArcPhysicalCenter A)^2+z.im^2 = (1/|A 1 0|)^2 := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hDet : G.det.val = 1 := A.det_coe
  change (G • z).im = z.im at h
  rw [UpperHalfPlane.im_smul_eq_div_normSq,hDet,abs_one,one_mul] at h
  have hPos : 0 < Complex.normSq (UpperHalfPlane.denom G z) :=
    UpperHalfPlane.normSq_denom_pos G z.im_ne_zero
  have he := (div_eq_iff hPos.ne').mp h
  have he' : Complex.normSq (UpperHalfPlane.denom G z) = 1 :=
    mul_left_cancel₀ z.im_pos.ne' (by simpa only [mul_one] using he.symm)
  change Complex.normSq ((A 1 0:ℂ)*(z:ℂ)+A 1 1) = 1 at he'
  have hF : (A 1 0*z.re+A 1 1)^2+(A 1 0*z.im)^2 = 1 := by
    simpa [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two] using he'
  rw [redArcPhysicalCenter,div_pow,one_pow,sq_abs]
  field_simp [hA]
  linear_combination hF

/-- The ideal endpoint of an entire genuine red ray is either the left
or the right end of its physical circle. This is proved in the fixed
Klein chart by the affine equation of that circle. -/
theorem redArc_ideal_ray_endpoint_eq_circle_end (u : ℍ) (q : ℂ)
    (hq : ‖q‖ = 1) (hI : q ≠ Complex.I) (c R : ℝ)
    (hArc : ∀ z : ℍ, klein z ∈ segment ℝ (klein u) q → (z.re-c)^2+z.im^2 = R^2) :
    let r := q.re/(1-q.im)
    r = c-R ∨ r = c+R := by
  intro r
  let L (p : ℂ) := (1+p.im)-2*c*p.re+(c^2-R^2)*(1-p.im)
  have hEq (z : ℍ) (hz : (z.re-c)^2+z.im^2 = R^2) : L (klein z) = 0 := by
    change (1+(z.re^2+z.im^2-1)/kleinDenom z)-2*c*(2*z.re/kleinDenom z)+
      (c^2-R^2)*(1-(z.re^2+z.im^2-1)/kleinDenom z) = 0
    field_simp [(kleinDenom_pos z).ne']
    dsimp only [kleinDenom]
    linear_combination 2*hz
  let p := (1/2:ℝ) • klein u+(1/2:ℝ) • q
  have hp : p ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),hq]
    linarith only [klein_norm_lt_one u]
  let z := kleinHomeomorph.symm ⟨p,hp⟩
  have hz : klein z = p := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨p,hp⟩)
  have hP : L p = 0 := by
    rw [←hz]
    exact hEq z (hArc z ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,hz.symm⟩)
  have hU : L (klein u) = 0 := hEq u (hArc u (left_mem_segment ℝ _ _))
  have hQ : L q = 0 := by
    simp only [L,p,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hP hU ⊢
    linear_combination 2*hP-hU
  have hNorm2 : q.re^2+q.im^2 = 1 := by
    have he := congrArg (fun a : ℝ => a^2) hq
    rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at he
    simpa only [pow_two] using he
  have hDen : 0 < 1-q.im := by
    have he := (Complex.im_le_norm q).trans (le_of_eq hq)
    apply sub_pos.mpr (lt_of_le_of_ne he ?_)
    intro hn
    apply hI
    apply Complex.ext _ hn
    change q.re = 0
    rw [hn] at hNorm2
    nlinarith only [hNorm2]
  have hRep : (1-q.im)*r = q.re := by
    dsimp only [r]
    rw [←mul_div_assoc,mul_div_cancel_left₀ _ hDen.ne']
  have hRep₂ : (1-q.im)*r^2 = 1+q.im := by
    apply (mul_left_inj' hDen.ne').mp
    have he : ((1-q.im)*r)^2 = (q.re)^2 := congrArg (fun s : ℝ => s^2) hRep
    linear_combination he+hNorm2
  have hR₂ : (r-c)^2 = R^2 := by
    apply (mul_left_inj' hDen.ne').mp
    simp only [L] at hQ
    linear_combination hQ+hRep₂-2*c*hRep
  have hFactors := (mul_eq_zero.mp (show (r-c-R)*(r-c+R) = 0 by linear_combination hR₂))
  exact hFactors.symm.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])

/-- At the ideal endpoint of a genuine red ray, its signed endpoint
angle is determined by which side its finite endpoint lies on. -/
theorem redArc_ideal_ray_endpoint_angle (u : ℍ) (q : ℂ)
    (hq : ‖q‖ = 1) (hI : q ≠ Complex.I) (c R : ℝ) (hR : 0 < R)
    (hArc : ∀ z : ℍ, klein z ∈ segment ℝ (klein u) q → (z.re-c)^2+z.im^2 = R^2) :
    let r := q.re/(1-q.im)
    (u.re < r → redArcAbscissaAngle c R r = Real.pi/2) ∧
      (r < u.re → redArcAbscissaAngle c R r = -(Real.pi/2)) := by
  intro r
  have hu := hArc u (left_mem_segment ℝ _ _)
  have hAbs : |u.re-c| < R := by
    apply (sq_lt_sq₀ (abs_nonneg _) hR.le).mp
    rw [sq_abs]
    linarith only [hu,sq_pos_of_pos u.im_pos]
  have hBounds := abs_lt.mp hAbs
  rcases redArc_ideal_ray_endpoint_eq_circle_end u q hq hI c R hArc with h | h
  · refine ⟨fun h' => False.elim ?_,fun _ => ?_⟩
    · linarith only [h,h',hBounds.1]
    · rw [show r = c-R from h]
      exact redArcAbscissaAngle_endpoint_left c R hR
  · refine ⟨fun _ => ?_,fun h' => False.elim ?_⟩
    · rw [show r = c+R from h]
      exact redArcAbscissaAngle_endpoint_right c R hR
    · linarith only [h,h',hBounds.2]

end WP.V5.Brownian.BC
