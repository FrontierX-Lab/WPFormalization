import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistDevelop

/-! The derivative of the normalized exponential chart and the transferred slope estimate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Topology UpperHalfPlane MatrixGroups Manifold

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path

open WP.Geometry.HyperbolicModel Axial

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I


theorem axis_map_deriv_all (A : SL₂) (z : ℍ) :
    HasDerivAt (axisMap A) ((UpperHalfPlane.denom (A : GL (Fin 2) ℝ) z ^ 2)⁻¹) (z : ℂ) := by
  have h : (A : GL (Fin 2) ℝ).val.det = 1 := by simp
  have d := (UpperHalfPlane.hasStrictDerivAt_smul (show
    0 < (A : GL (Fin 2) ℝ).val.det from h.symm ▸ zero_lt_one) z).hasDerivAt
  rw [h,Complex.ofReal_one,one_div] at d
  exact d

theorem waist_develop_analytic (A : SL₂) {w : ℂ} (hw : 0 < (waistExp w).im) :
    AnalyticAt ℂ (waistDevelop A) w := by
  have ha : AnalyticAt ℂ (axisMap A) (waistExp w) :=
    DifferentiableOn.analyticAt (s := {z : ℂ | 0 < z.im})
      (fun z hz => (axis_map_deriv_all A ⟨z,hz⟩).differentiableAt.differentiableWithinAt)
      (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hw))
  have hE : AnalyticAt ℂ Complex.exp w := analyticAt_id.cexp
  exact ha.comp (show AnalyticAt ℂ waistExp w from hE.mul analyticAt_const)

theorem waist_develop_derivative (A : SL₂) {w : ℂ} (hw : 0 < (waistExp w).im)
    (hn : ‖waistExp w‖ ≤ 2 * (waistExp w).im) :
    deriv (waistDevelop A) w ≠ 0 ∧ ‖deriv (waistDevelop A) w‖ ≤ 2 * (waistAxis A w).im := by
  let z : ℍ := ⟨waistExp w,hw⟩
  have hd : deriv (waistDevelop A) w =
      (UpperHalfPlane.denom (A : GL (Fin 2) ℝ) z ^ 2)⁻¹ * waistExp w :=
    ((show HasDerivAt (axisMap A)
      ((UpperHalfPlane.denom (A : GL (Fin 2) ℝ) z ^ 2)⁻¹) (waistExp w) from
      axis_map_deriv_all A z).comp w (waist_exp_deriv w)).deriv
  have he : waistAxis A w = A • z := by
    change A • UpperHalfPlane.ofComplex (z : ℂ) = _
    rw [UpperHalfPlane.ofComplex_apply]
  have hi := UpperHalfPlane.im_smul_eq_div_normSq (A : GL (Fin 2) ℝ) z
  rw [show (A : GL (Fin 2) ℝ).det.val = 1 by simp,abs_one,one_mul,
    Complex.normSq_eq_norm_sq] at hi
  rw [hd]
  refine ⟨mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (UpperHalfPlane.denom_ne_zero _ _)))
    (show waistExp w ≠ 0 from fun h => by simp [h] at hw),?_⟩
  rw [he,norm_mul,norm_inv,norm_pow]
  change _ ≤ 2 * ((A : GL (Fin 2) ℝ) • z).im
  rw [hi,div_eq_mul_inv,← mul_assoc,mul_comm _ ‖waistExp w‖]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

theorem waist_develop_slope (A : SL₂) {w : ℂ} (hw : 0 < (waistExp w).im)
    (hn : ‖waistExp w‖ ≤ 2 * (waistExp w).im)
    {f : ℂ → ℂ} (hf : AnalyticAt ℂ f (waistDevelop A w)) (q : ℂ) {C : ℝ}
    (hc : (waistAxis A w).im * ‖deriv f (waistDevelop A w) / (f (waistDevelop A w) - q)‖ ≤ C) :
    ‖deriv (f ∘ waistDevelop A) w / ((f ∘ waistDevelop A) w - q)‖ ≤ 2 * C := by
  rw [deriv_comp _ hf.differentiableAt (waist_develop_analytic A hw).differentiableAt,
    Function.comp_apply,mul_comm (deriv f _),mul_div_assoc,norm_mul]
  exact (mul_le_mul_of_nonneg_right (waist_develop_derivative A hw hn).2
    (norm_nonneg _)).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc zero_le_two)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path
