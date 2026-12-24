import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCubicAngleInverse
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalLambdaReadout

/-! The nearest-height equations in the actual corner frame are exactly
the original cubic sine and log-lambda ratios. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

/-- The actual reciprocal height in a cusp row is the quadratic in its
two physical lower entries, including the pole at infinity. -/
theorem actual_origin_reciprocal_height_lower_row (A : SL(2, ℝ)) (z : ℍ) :
    1 / (A • z).im =
      ((A 1 0*z.re+A 1 1)^2+(A 1 0*z.im)^2) / z.im := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ A
  let d := UpperHalfPlane.denom G z
  change 1 / (G • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq]
  change 1 / (|A.val.det| * z.im / Complex.normSq d) = _
  rw [A.property,abs_one,one_mul,one_div_div,Complex.normSq_apply]
  have hr : d.re = A 1 0*z.re+A 1 1 := by
    change (((A 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A 1 1 : ℝ) : ℂ)).re = _
    simp
  have hi : d.im = A 1 0*z.im := by
    change (((A 1 0 : ℝ) : ℂ) * (z : ℂ) + ((A 1 1 : ℝ) : ℂ)).im = _
    simp
  rw [hr,hi]
  ring

/-- For the genuine ordered corners zero, one and infinity, the three
equal nearest heights read the exact BC side ratios of the positive tile. -/
theorem actual_origin_cubic_lambda_ratios_of_equal_height (A B C : SL(2, ℝ)) (z : ℍ)
    (hA : A 1 0 = 0) (hB : B 1 1 = 0) (hC : C 1 1 = -C 1 0)
    (hAB : 1 / (A • z).im = 1 / (B • z).im)
    (hAC : 1 / (A • z).im = 1 / (C • z).im) :
    let p := actualOriginCenterAngles z
    let x := actualOriginPhysicalLambda B C
    0 < x ∧
      actualOriginPhysicalLambda C A / x = Real.sin p.1 / Real.sin (p.1+p.2) ∧
      actualOriginPhysicalLambda A B / x = Real.sin p.2 / Real.sin (p.1+p.2) := by
  intro p x
  let a := |A 1 1|
  let b := |B 1 0|
  let c := |C 1 0|
  let u := (z : ℂ)
  let v := 1 - star u
  have hNonzero (M : SL(2, ℝ)) : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
    by_contra! h
    have he := M.det_coe
    rw [Matrix.det_fin_two,h.1,h.2,mul_zero,mul_zero,sub_zero] at he
    exact zero_ne_one he
  have ha : 0 < a := abs_pos.mpr ((hNonzero A).resolve_left (not_not.mpr hA))
  have hb : 0 < b := abs_pos.mpr ((hNonzero B).resolve_right (not_not.mpr hB))
  have hc : 0 < c := abs_pos.mpr (fun he => (hNonzero C).resolve_left (not_not.mpr he)
    (by rw [hC,he,neg_zero]))
  have hR := actual_origin_reciprocal_height_lower_row
  rw [hR,hR,hA,hB] at hAB
  rw [hR,hR,hA,hC] at hAC
  have hBSq := (div_left_inj' z.im_pos.ne').mp hAB
  have hCSq := (div_left_inj' z.im_pos.ne').mp hAC
  have hU : ‖u‖^2 = z.re^2+z.im^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    change z.re*z.re+z.im*z.im = _
    ring
  have hV : ‖v‖^2 = (1-z.re)^2+z.im^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    have hVR : v.re = 1-z.re := by simp [v,u]
    have hVI : v.im = z.im := by simp [v,u]
    rw [hVR,hVI]
    ring
  have hBu : a = b*‖u‖ := by
    apply (sq_eq_sq₀ ha.le (mul_nonneg hb.le (norm_nonneg _))).mp
    dsimp only [a,b]
    rw [mul_pow,hU,sq_abs,sq_abs]
    linear_combination hBSq
  have hCv : a = c*‖v‖ := by
    apply (sq_eq_sq₀ ha.le (mul_nonneg hc.le (norm_nonneg _))).mp
    dsimp only [a,c]
    rw [mul_pow,hV,sq_abs,sq_abs]
    linear_combination hCSq
  have hx : x = b*c := by simp [x,b,c,actualOriginPhysicalLambda,hB,hC,abs_mul]
  have hCA : actualOriginPhysicalLambda C A = a*c := by
    simp [a,c,actualOriginPhysicalLambda,hA,abs_mul,mul_comm]
  have hBA : actualOriginPhysicalLambda A B = a*b := by
    simp [a,b,actualOriginPhysicalLambda,hA,abs_mul]
  have hAngle := actual_origin_center_angles_readout z
  refine ⟨by rw [hx]; exact mul_pos hb hc,?_,?_⟩
  · rw [hAngle.2.2.2.1,hCA,hx,hBu]
    field_simp [hb.ne',hc.ne']
    rfl
  · rw [hAngle.2.2.2.2.1,hBA,hx,hCv]
    field_simp [hb.ne',hc.ne']
    rfl

end WP.V5.Brownian.BC
