import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickCylinder

/-! The cylinder weight is integrable over the plane with a fixed total integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Real Filter MeasureTheory Set Metric
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cylinder


def kernel (a : ℝ) (z : ℂ) : ℝ := (1 + |log ‖z‖ - a|) ^ (-(3 / 2) : ℝ) / ‖z‖ ^ 2

theorem kernel_nonneg (a : ℝ) (z : ℂ) : 0 ≤ kernel a z := by
  unfold kernel
  positivity

theorem translated_line (a : ℝ) : (∫ t : ℝ, (1 + |t - a|) ^ (-(3 / 2) : ℝ)) = 4 := by
  let f := fun x : ℝ => (1 + x) ^ (-(3 / 2) : ℝ)
  have he : (∫ t : ℝ, f |t - a|) = ∫ t : ℝ, f |t| :=
    integral_add_right_eq_self (fun t => f |t|) (-a)
  have ht : (fun x : ℝ => 1 + x) '' Ioi 0 = Ioi 1 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change 0 < y at hy
      exact lt_add_of_pos_right (1 : ℝ) hy
    intro hx
    change 1 < x at hx
    exact ⟨x - 1,mem_Ioi.mpr (sub_pos.mpr hx),add_sub_cancel _ _⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (s := Ioi (0 : ℝ)) (f := fun x : ℝ => 1 + x) (f' := fun _ => 1)
    (fun x _ => (hasDerivAt_id' x).const_add 1 |>.hasDerivWithinAt)
    (fun _ _ _ _ h => add_left_cancel h) (fun y => y ^ (-(3 / 2) : ℝ))
  rw [ht,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one] at h
  simp only [abs_one,one_smul] at h
  change (∫ t : ℝ, f |t - a|) = _
  rw [he,integral_comp_abs,show (∫ t in Ioi (0 : ℝ), f t) = _ from h.symm]
  norm_num

theorem kernel_integral (a : ℝ) : (∫ z, kernel a z) = 8 * π := by
  have hp : log '' Ioi 0 = univ :=
    eq_univ_of_forall fun t => ⟨exp t,exp_pos _,log_exp t⟩
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (f' := fun x => x⁻¹) (fun _ hx => (hasDerivAt_log (ne_of_gt hx)).hasDerivWithinAt)
    log_injOn_pos (fun t => (1 + |t - a|) ^ (-(3 / 2) : ℝ))
  rw [hp,setIntegral_univ,translated_line] at h
  let f := fun t : ℝ => (1 + |log t - a|) ^ (-(3 / 2) : ℝ) / t ^ 2
  have he : (∫ y in Ioi (0 : ℝ), y * f y) = 4 := by
    refine Eq.trans ?_ h.symm
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : 0 < y := hy
    dsimp only
    rw [abs_of_pos (inv_pos.mpr hy'),smul_eq_mul]
    unfold f
    field_simp
  change (∫ z : ℂ, f ‖z‖) = _
  rw [integral_fun_norm_addHaar]
  simp only [Complex.finrank_real_complex,Nat.reduceSub,pow_one,nsmul_eq_mul,smul_eq_mul,he]
  rw [Measure.real,Complex.volume_ball]
  norm_num
  ring

theorem kernel_integrable (a : ℝ) : Integrable (kernel a) := by
  apply Integrable.of_integral_ne_zero
  rw [kernel_integral]
  positivity

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cylinder
