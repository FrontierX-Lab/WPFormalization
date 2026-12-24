import Papers.WP.Proof.Geometry.CayleyAreaChange
import Papers.WP.Proof.Geometry.PoincareRadialIntegral

noncomputable section
open scoped UpperHalfPlane ENNReal
open MeasureTheory Metric
namespace WP.Geometry.HyperbolicArea

lemma tanh_half_nonneg (r:ℝ) (hr:0≤r) : 0≤Real.tanh (r/2) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le

lemma disk_density_area_eq (r:ℝ) :
    4*Real.pi*Real.tanh (r/2)^2/(1-Real.tanh (r/2)^2)=
      2*Real.pi*(Real.cosh r-1) := by
  have hcosh : Real.cosh r=Real.cosh (r/2)^2+Real.sinh (r/2)^2 := by
    convert Real.cosh_two_mul (r/2) using 1
    congr 1
    ring
  have hid := Real.cosh_sq_sub_sinh_sq (r/2)
  have hc : Real.cosh (r/2)≠0 := ne_of_gt (Real.cosh_pos _)
  rw [Real.tanh_eq_sinh_div_cosh,div_pow,one_sub_div (pow_ne_zero 2 hc)]
  rw [hid,hcosh]
  field_simp
  nlinarith

/-- The exact area of every genuine Poincare metric ball, for the existing
Mathlib hyperbolic volume. Radius zero is included. -/
theorem volume_ball (z:ℍ) (r:ℝ) (hr:0≤r) :
    volume (Metric.ball z r)=ENNReal.ofReal (2*Real.pi*(Real.cosh r-1)) := by
  rw [volume_ball_eq_at_I,volume_ball_I_eq_lintegral_disk,
    poincare_density_integral_disk _ (tanh_half_nonneg r hr) (Real.tanh_lt_one _),
    disk_density_area_eq]

end WP.Geometry.HyperbolicArea
