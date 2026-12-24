import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Geometry.AxisTubeCoordinates

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FirstExteriorArc
open Set Metric WP.Geometry.HyperbolicModel Axial
open Axial.CyclicCoordinates

lemma closest_axis_foot_norm (z : ℍ) (u : ℝ)
    (hmin : ∀ t : ℝ,dist (axis u) z≤dist (axis t) z) :
    ‖(z:ℂ)‖=Real.exp u := by
  have hd : dist z (axis u)≤dist z (axis (Real.log ‖(z:ℂ)‖)) := by
    simpa only [dist_comm] using hmin (Real.log ‖(z:ℂ)‖)
  have hc : Real.cosh (dist z (axis u))≤Real.cosh (dist z (axis (Real.log ‖(z:ℂ)‖))) :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg dist_nonneg] using hd)
  rw [cosh_dist_axis z u,dist_axis_nearest,cosh_axis_transverse_distance] at hc
  have hh := (div_le_div_iff₀ (by positivity : 0<2*z.im*Real.exp u) z.im_pos).mp hc
  have hmul : (‖(z:ℂ)‖^2+(Real.exp u)^2)*z.im≤
      (2*‖(z:ℂ)‖*Real.exp u)*z.im := by nlinarith only [hh]
  have hsq : (‖(z:ℂ)‖-Real.exp u)^2≤0 := by
    have hl := (mul_le_mul_iff_left₀ z.im_pos).mp hmul
    nlinarith only [hl]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

lemma closest_framed_axis_norm (P : SL(2,ℝ)) (u : ℝ) (z : ℍ)
    (hmin : ∀ t : ℝ,dist (conjugateAxis P u) z≤dist (conjugateAxis P t) z) :
    ‖((P⁻¹ • z:ℍ):ℂ)‖=Real.exp u := by
  apply closest_axis_foot_norm (P⁻¹ • z) u
  intro t
  have he (r : ℝ) : dist (axis r) (P⁻¹ • z)=dist (conjugateAxis P r) z := by
    have hh := ((isometry_smul ℍ P).dist_eq (axis r) (P⁻¹ • z)).symm
    simpa only [conjugateAxis,smul_inv_smul] using hh
  rw [he u,he t]
  exact hmin t

lemma norm_axis (u : ℝ) : ‖((axis u:ℍ):ℂ)‖=Real.exp u := by
  rw [Complex.norm_def,Complex.normSq_apply]
  simp only [UpperHalfPlane.coe_re,UpperHalfPlane.coe_im,axis_re,axis_im,zero_mul,zero_add]
  rw [←pow_two,Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos u)]

end WP.V5.Stage1.FirstExteriorArc
