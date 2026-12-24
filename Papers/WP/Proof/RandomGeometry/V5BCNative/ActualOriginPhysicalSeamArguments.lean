import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNearestSeamOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginCubicAngleInverse

/-! The actual common-circle nearest-cusp comparison is a strict
polar-angle inequality on both ends of a physical seam. -/

noncomputable section
set_option autoImplicit false

open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation

namespace WP.V5.Brownian.BC

private theorem physical_seam_arg_bounds (z : ℍ) :
    0 < Complex.arg (z : ℂ) ∧ Complex.arg (z : ℂ) < Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr z.im_pos.le) ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr z.im_pos.ne')⟩
  intro h
  have hs := Complex.norm_mul_sin_arg (z : ℂ)
  rw [←h,Real.sin_zero,mul_zero] at hs
  exact z.im_pos.ne' hs.symm

/-- The actual nearest-site inequalities in the same normalized seam give
the strict BC angle test for the two original centers, without separately
postulating either a shared radius or the angle order. -/
theorem actual_origin_nearest_seam_arguments_strict (A B C : SL(2, ℝ)) (z w : ℍ)
    (hA : A 1 0 = 0) (hB : B 1 1 = 0) (hC : C 1 1 = -C 1 0)
    (hZab : 1 / (A • z).im = 1 / (B • z).im)
    (hWab : 1 / (A • w).im = 1 / (B • w).im)
    (hZac : 1 / (A • z).im = 1 / (C • z).im)
    (hWac : 1 / (A • w).im < 1 / (C • w).im) :
    Complex.arg (z : ℂ) < Complex.arg (w : ℂ) := by
  obtain ⟨hR,hRe⟩ := actual_origin_nearest_seam_strict_order A B C z w hA hB hC hZab hWab hZac hWac
  have hN : ‖(z : ℂ)‖ = ‖(w : ℂ)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply]
    change z.re * z.re + z.im * z.im = w.re * w.re + w.im * w.im
    simpa only [pow_two] using hR
  have hz := physical_seam_arg_bounds z
  have hw := physical_seam_arg_bounds w
  let θ := Complex.arg (z : ℂ)
  let φ := Real.pi - Complex.arg (w : ℂ)
  have hΦ : 0 < φ ∧ φ < Real.pi := ⟨sub_pos.mpr hw.2,sub_lt_self _ hw.1⟩
  have hr : 0 < ‖(z : ℂ)‖ := by
    apply norm_pos_iff.mpr
    intro he
    exact z.im_pos.ne' (congrArg Complex.im he)
  have hS : -‖(z : ℂ)‖ * Real.cos φ < ‖(z : ℂ)‖ * Real.cos θ := by
    change -‖(z : ℂ)‖ * Real.cos (Real.pi - Complex.arg (w : ℂ)) <
      ‖(z : ℂ)‖ * Real.cos (Complex.arg (z : ℂ))
    rw [Real.cos_pi_sub,neg_mul_neg,hN,Complex.norm_mul_cos_arg]
    rw [←hN,Complex.norm_mul_cos_arg]
    exact hRe
  have h := actual_origin_adjacent_seam_angle_sum_lt_pi θ φ _ hz hΦ hr hS
  dsimp only [θ,φ] at h
  linarith

/-- Changing the original incoming triangle endpoints zero and one to
zero and infinity converts the two center angles into a single argument. -/
theorem actual_origin_center_angle_sum_eq_seam_arg (z : ℍ) :
    Complex.arg ((z : ℂ) / (1 - (z : ℂ))) =
      (actualOriginCenterAngles z).1 + (actualOriginCenterAngles z).2 := by
  let p := actualOriginCenterAngles z
  have hp := actual_origin_center_angles_readout z
  have hπ : p.1 + p.2 < Real.pi := hp.2.2.1
  have h₁ : p.1 = Complex.arg (1 - star (z : ℂ)) := rfl
  have h₂ : p.2 = Complex.arg (z : ℂ) := rfl
  have hZ : (z : ℂ) ≠ 0 := by
    intro h
    exact z.im_pos.ne' (congrArg Complex.im h)
  have hDen : 1 - (z : ℂ) ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.sub_im,Complex.one_im,Complex.zero_im,zero_sub] at hi
    exact z.im_pos.ne' (neg_eq_zero.mp hi)
  have hConj : (starRingEnd ℂ) (1 - star (z : ℂ)) = 1 - (z : ℂ) := by simp
  have hNeg : Complex.arg (1 - (z : ℂ)) = -p.1 := by
    have hNot : p.1 ≠ Real.pi := (show p.1 < Real.pi by linarith only [hπ,hp.2.1]).ne
    rw [←hConj,Complex.arg_conj,←h₁]
    simp only [hNot,↓reduceIte]
  have hArg : (Complex.arg ((z : ℂ) / (1 - (z : ℂ))) : Real.Angle) =
      ((p.1 + p.2 : ℝ) : Real.Angle) := by
    rw [Complex.arg_div_coe_angle hZ hDen,hNeg,←h₂,Real.Angle.coe_add,Real.Angle.coe_neg]
    abel
  exact (Complex.arg_coe_angle_eq_iff_eq_toReal.mp hArg).trans
    (Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
      ⟨by linarith only [Real.pi_pos,hp.1,hp.2.1],hπ.le⟩)

/-- The nearest-site test gives the strict incoming-child angle
inequality once both physical centers are expressed in the seam frame. -/
theorem actual_origin_nearest_seam_child_angle_sum (A B C : SL(2, ℝ)) (z w v : ℍ)
    {r : ℝ} (hr : 0 < r) (hW : (w : ℂ) = r * ((v : ℂ) / (1 - (v : ℂ))))
    (hA : A 1 0 = 0) (hB : B 1 1 = 0) (hC : C 1 1 = -C 1 0)
    (hZab : 1 / (A • z).im = 1 / (B • z).im)
    (hWab : 1 / (A • w).im = 1 / (B • w).im)
    (hZac : 1 / (A • z).im = 1 / (C • z).im)
    (hWac : 1 / (A • w).im < 1 / (C • w).im) :
    Complex.arg (z : ℂ) < (actualOriginCenterAngles v).1 + (actualOriginCenterAngles v).2 := by
  have h := actual_origin_nearest_seam_arguments_strict A B C z w hA hB hC hZab hWab hZac hWac
  rw [hW,Complex.arg_real_mul _ hr,actual_origin_center_angle_sum_eq_seam_arg] at h
  exact h

end WP.V5.Brownian.BC
