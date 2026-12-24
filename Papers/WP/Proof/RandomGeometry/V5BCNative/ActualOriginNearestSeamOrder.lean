import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCubicLambdaRatios

/-! The inverse Delaunay inequality on an actual original side follows
from the same three reciprocal heights which define the positive faces. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

/-- In the normalized common infinity-zero seam frame, sharing the two
nearest original sites fixes the radius. If the first third site is
strictly farther at the second center, the centers are in strict order. -/
theorem actual_origin_nearest_seam_strict_order (A B C : SL(2, ℝ)) (z w : ℍ)
    (hA : A 1 0 = 0) (hB : B 1 1 = 0) (hC : C 1 1 = -C 1 0)
    (hZab : 1 / (A • z).im = 1 / (B • z).im)
    (hWab : 1 / (A • w).im = 1 / (B • w).im)
    (hZac : 1 / (A • z).im = 1 / (C • z).im)
    (hWac : 1 / (A • w).im < 1 / (C • w).im) :
    z.re^2+z.im^2 = w.re^2+w.im^2 ∧ w.re < z.re := by
  have hR := actual_origin_reciprocal_height_lower_row
  rw [hR,hR,hA,hB] at hZab hWab
  rw [hR,hR,hA,hC] at hZac hWac
  have hZab' := (div_left_inj' z.im_pos.ne').mp hZab
  have hWab' := (div_left_inj' w.im_pos.ne').mp hWab
  have hZac' := (div_left_inj' z.im_pos.ne').mp hZac
  have hWac' := (div_lt_div_iff_of_pos_right w.im_pos).mp hWac
  have hB₀ : B 1 0 ≠ 0 := by
    intro h
    have hd := B.det_coe
    rw [Matrix.det_fin_two,h,hB,mul_zero,mul_zero,sub_zero] at hd
    exact zero_ne_one hd
  have hC₀ : C 1 0 ≠ 0 := by
    intro h
    have hd := C.det_coe
    rw [Matrix.det_fin_two,hC,h,neg_zero,mul_zero,mul_zero,sub_zero] at hd
    exact zero_ne_one hd
  have hRadius : z.re^2+z.im^2 = w.re^2+w.im^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hB₀)
    linear_combination hWab' - hZab'
  refine ⟨hRadius,?_⟩
  apply lt_of_mul_lt_mul_left (a := (C 1 0)^2 * 2) _ (by positivity)
  calc
    ((C 1 0)^2*2) * w.re =
        (C 1 0)^2 * (w.re^2+w.im^2+1) - ((C 1 0*w.re + -C 1 0)^2+(C 1 0*w.im)^2) := by ring
    _ < (C 1 0)^2 * (z.re^2+z.im^2+1) - ((C 1 0*z.re + -C 1 0)^2+(C 1 0*z.im)^2) := by
      rw [←hRadius,←hZac']
      have hHeight :
          ((0*z.re + A 1 1)^2+(0*z.im)^2) = ((0*w.re + A 1 1)^2+(0*w.im)^2) := by ring
      rw [hHeight]
      exact sub_lt_sub_left hWac' _
    _ = ((C 1 0)^2*2) * z.re := by ring

end WP.V5.Brownian.BC
