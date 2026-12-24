import Papers.WP.Proof.Local.AnnularFibreBounds.Areas
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.AnnularBound
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.CyclicModels
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicCompactCore

lemma cosh_eq_one_add_two_sinh_half_sq (x : ℝ) :
    Real.cosh x=1+2*Real.sinh (x/2)^2 := by
  have ht:=Real.cosh_two_mul (x/2)
  have hi:=Real.cosh_sq_sub_sinh_sq (x/2)
  rw [show 2*(x/2)=x by ring] at ht
  nlinarith

/-- Exact physical transverse-distance formula, in the actual H² metric. -/
lemma diagonal_displacement_half_sinh (L : ℝ) (hL : 0<L) (z : ℍ) :
    Real.sinh (dist z (projectSL (diagonal L) • z)/2)=
      Real.sinh (L/2)*Real.cosh (Metric.infDist z (range axis)) := by
  change Real.sinh (dist z (diagonal L • z)/2)=_
  have ht : Real.cosh (Metric.infDist z (range axis))^2=1+(z.re/z.im)^2 := by
    rw [infDist_axis,Real.cosh_arsinh,Real.sq_sqrt (by positivity),sq_abs]
  have hs:=congrArg (fun q : ℝ=>q*Real.sinh (L/2)^2) ht
  have hd:=cosh_diagonal_displacement L z
  rw [cosh_eq_one_add_two_sinh_half_sq (dist z (diagonal L • z)),
    cosh_eq_one_add_two_sinh_half_sq L] at hd
  apply (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (by positivity)) (by positivity)).mp
  nlinarith

lemma hyperbolic_root_transverse_iff (L : ℝ) (hL : 0<L) (R : ℝ) (z : ℍ) :
    dist z (projectSL (diagonal L) • z)≤R ↔
      Real.cosh (Metric.infDist z (range axis))≤Real.sinh (R/2)/Real.sinh (L/2) := by
  have hsL : 0<Real.sinh (L/2):=Real.sinh_pos_iff.mpr (by linarith)
  rw [le_div_iff₀ hsL,mul_comm (Real.cosh (Metric.infDist z (range axis))) (Real.sinh (L/2)),
    ←diagonal_displacement_half_sinh L hL z,Real.sinh_le_sinh]
  constructor <;>intro h <;>linarith

lemma parabolic_root_height (R : ℝ) (z : ℍ)
    (hz : dist z (projectSL (unipotent 1) • z)≤R) :
    1≤2*Real.sinh (R/2)*z.im := by
  change dist z (unipotent 1 • z)≤R at hz
  rw [unipotent_smul,horizontal_displacement] at hz
  have hh : 1/(2*z.im)≤Real.sinh (R/2) := by
    have hh0 : Real.arsinh (1/(2*z.im))≤R/2 := by
      norm_num only [abs_one] at hz
      linarith
    have hh:=Real.sinh_le_sinh.mpr hh0
    rwa [Real.sinh_arsinh] at hh
  have hd:= (div_le_iff₀ (by positivity : 0<2*z.im)).mp hh
  nlinarith

lemma parabolic_root_height_pos (R : ℝ) (hR : 0<R) (z : ℍ)
    (hz : dist z (projectSL (unipotent 1) • z)≤R) :
    1/(2*Real.sinh (R/2))≤z.im := by
  apply (div_le_iff₀ (by positivity : 0<2*Real.sinh (R/2))).mpr
  nlinarith [parabolic_root_height R z hz]

lemma parabolic_root_height_iff (R : ℝ) (hR : 0<R) (z : ℍ) :
    dist z (projectSL (unipotent 1) • z)≤R ↔ 1/(2*Real.sinh (R/2))≤z.im := by
  constructor
  · exact parabolic_root_height_pos R hR z
  · intro hz
    have hs : 0<Real.sinh (R/2):=Real.sinh_pos_iff.mpr (by linarith)
    have hp:= (div_le_iff₀ (by positivity : 0<2*Real.sinh (R/2))).mp hz
    have hh : 1/(2*z.im)≤Real.sinh (R/2):=
      (div_le_iff₀ (by positivity : 0<2*z.im)).mpr (by nlinarith)
    have hh0 : Real.arsinh (1/(2*z.im))≤R/2 := by
      apply Real.sinh_le_sinh.mp
      rwa [Real.sinh_arsinh]
    change dist z (unipotent 1 • z)≤R
    rw [unipotent_smul,horizontal_displacement]
    norm_num only [abs_one]
    linarith

lemma hyperbolic_root_slope (L : ℝ) (hL : 0<L) (R : ℝ) (hR : 0≤R) (z : ℍ)
    (hz : dist z (projectSL (diagonal L) • z)≤R) :
    |z.re/z.im|≤Real.sinh (R/2)/Real.sinh (L/2) := by
  change dist z (diagonal L • z)≤R at hz
  have hc : Real.cosh (dist z (diagonal L • z))≤Real.cosh R :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg dist_nonneg,abs_of_nonneg hR] using hz)
  rw [cosh_diagonal_displacement] at hc
  have hLl : Real.cosh L=1+2*Real.sinh (L/2)^2 := by
    have ht:=Real.cosh_two_mul (L/2)
    have hi:=Real.cosh_sq_sub_sinh_sq (L/2)
    rw [show 2*(L/2)=L by ring] at ht
    nlinarith
  have hRr : Real.cosh R=1+2*Real.sinh (R/2)^2 := by
    have ht:=Real.cosh_two_mul (R/2)
    have hi:=Real.cosh_sq_sub_sinh_sq (R/2)
    rw [show 2*(R/2)=R by ring] at ht
    nlinarith
  rw [hLl,hRr] at hc
  have hsL : 0<Real.sinh (L/2):=Real.sinh_pos_iff.mpr (by linarith)
  have hsR : 0≤Real.sinh (R/2):=Real.sinh_nonneg_iff.mpr (by linarith)
  apply (le_div_iff₀ hsL).mpr
  have hh : (|z.re/z.im| * Real.sinh (L/2))^2≤Real.sinh (R/2)^2 := by
    nlinarith [sq_nonneg (Real.sinh (L/2)),sq_abs (z.re/z.im)]
  exact (sq_le_sq₀ (by positivity) hsR).mp hh

lemma uniform_slope_strip_area_bound (L : ℝ) (hL : 0<L) (R : ℝ) (hR : 0≤R) :
    2*(Real.sinh (R/2)/Real.sinh (L/2))*L≤4*Real.sinh (R/2) := by
  have hsL : 0<Real.sinh (L/2):=Real.sinh_pos_iff.mpr (by linarith)
  have hsR : 0≤Real.sinh (R/2):=Real.sinh_nonneg_iff.mpr (by linarith)
  have hh : L/2≤Real.sinh (L/2):=Real.self_le_sinh_iff.mpr (by linarith)
  apply (le_of_mul_le_mul_right _ hsL)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh hsR]

end WP.V5.Stage1.AnnularBound
