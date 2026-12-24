import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.CollarTensor
import Papers.WP.Proof.Geometry.AxisTubeCoordinates

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial
open WP.V5.Spectral.RelativeCollar WP.V5.Spectral.CollarInflation
open Set Metric
open scoped UpperHalfPlane MatrixGroups

lemma arsinh_abs_eq_abs (x : ℝ) : Real.arsinh |x|=|Real.arsinh x| := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx,abs_of_nonneg (Real.arsinh_nonneg_iff.mpr hx)]
  · have hn : x<0 := lt_of_not_ge hx
    rw [abs_of_neg hn,Real.arsinh_neg,abs_of_neg (Real.arsinh_neg_iff.mpr hn)]

/-- The original signed frame radius has actual absolute distance to
its genuine axis, without assuming a global coordinate metric law. -/
lemma abs_frameRadial_eq_axis_distance (P : SL(2,ℝ)) (z : ℍ) :
    |frameRadial P z|=infDist (P⁻¹ • z) (range axis) := by
  rw [frameRadial,infDist_axis,arsinh_abs_eq_abs]

lemma cosh_add_le_mul_exp (x y : ℝ) (hy : 0≤y) :
    Real.cosh (x+y)≤Real.cosh x*Real.exp y := by
  rw [Real.cosh_add,←Real.cosh_add_sinh y,mul_add]
  nlinarith [mul_le_mul_of_nonneg_right (Real.sinh_lt_cosh x).le
    (Real.sinh_nonneg_iff.mpr hy)]

/-- TRUE multiplicative variation of the original circumference in ANY
actual SL frame. It includes deck-translated frames of the selected axis. -/
theorem frame_circumference_dist_control (P : SL(2,ℝ)) (ell : ℝ) (hell : 0≤ell) (z w : ℍ) :
    oldFermiDensity ell (frameRadial P z)≤
      oldFermiDensity ell (frameRadial P w)*Real.exp (dist z w) := by
  have hd : |frameRadial P z|≤|frameRadial P w|+dist z w := by
    rw [abs_frameRadial_eq_axis_distance,abs_frameRadial_eq_axis_distance]
    have h := Metric.infDist_le_infDist_add_dist
      (x:=P⁻¹ • z) (y:=P⁻¹ • w) (s:=range axis)
    simpa only [(isometry_smul ℍ P⁻¹).dist_eq] using h
  have hc : Real.cosh |frameRadial P z|≤Real.cosh (|frameRadial P w|+dist z w) :=
    Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (abs_nonneg _),abs_of_nonneg (add_nonneg (abs_nonneg _) dist_nonneg)]
      exact hd)
  calc
    _ = ell*Real.cosh |frameRadial P z| := by rw [Real.cosh_abs];rfl
    _ ≤ ell*(Real.cosh |frameRadial P w| * Real.exp (dist z w)) :=
      mul_le_mul_of_nonneg_left (hc.trans (cosh_add_le_mul_exp _ _ dist_nonneg)) hell
    _ = _ := by rw [Real.cosh_abs,oldFermiDensity];ring

/-- Fixed protection radius for the three-b support inside a four-b
core. No source or primitive-length lower bound occurs. -/
def protectionRadius : ℝ := Real.log (4/3:ℝ)

lemma protectionRadius_positive : 0<protectionRadius :=
  Real.log_pos (by norm_num)

lemma exp_dist_lt_four_thirds {z w : ℍ} (h : dist z w<protectionRadius) :
    Real.exp (dist z w)<(4/3:ℝ) := by
  calc
    _ < Real.exp protectionRadius := Real.exp_lt_exp.mpr h
    _ = _ := Real.exp_log (by norm_num)
end WP.V5.Spectral.UniformInjectivity
