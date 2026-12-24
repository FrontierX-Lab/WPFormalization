import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNMetricComparison

/-! A bounded radial parametrization of the punctured disk with Poincaré volume. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

namespace Poincare

def disk := {z : ℂ | 0 < Complex.normSq z ∧ Complex.normSq z < 1}

def depth (t : ℝ) := 1 - Real.log t

def scale (t : ℝ) := (Real.sqrt (t * depth t))⁻¹

def slope (t : ℝ) := -((depth t - 1) / (2 * Real.sqrt (t * depth t))) / (t * depth t)

def radial (z : ℂ) := scale (Complex.normSq z) • z

def width (z : ℂ) := ‖z‖ * depth (Complex.normSq z)

theorem depth_gt {z : ℂ} (h : z ∈ disk) : 1 < depth (Complex.normSq z) := by
  unfold depth
  linarith [Real.log_neg h.1 h.2]

theorem value {z : ℂ} (h : z ∈ disk) :
    Complex.normSq (radial z) = (depth (Complex.normSq z))⁻¹ := by
  have ht := h.1
  have hk := zero_lt_one.trans (depth_gt h)
  rw [radial,Complex.normSq_eq_norm_sq,norm_smul,mul_pow,← Complex.normSq_eq_norm_sq,
    Real.norm_eq_abs,sq_abs,scale,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

theorem norm_lt {z : ℂ} (h : z ∈ disk) : ‖radial z‖ < 1 := by
  have h₁ := inv_lt_one_of_one_lt₀ (depth_gt h)
  rw [← value h, Complex.normSq_eq_norm_sq] at h₁
  nlinarith

theorem injective : InjOn radial disk := by
  intro z hz w hw he
  have h := congrArg Complex.normSq he
  rw [value hz,value hw,inv_inj,depth,depth,sub_right_inj] at h
  have hn := Real.log_injOn_pos hz.1 hw.1 h
  have h₁ := hz.1
  have h₂ := zero_lt_one.trans (depth_gt hz)
  have hs : scale (Complex.normSq z) ≠ 0 := by unfold scale; positivity
  rw [radial,radial,← hn] at he
  exact smul_right_injective _ hs he

theorem derivative_scale {z : ℂ} (h : z ∈ disk) :
    HasDerivAt scale (slope (Complex.normSq z)) (Complex.normSq z) := by
  let t := Complex.normSq z
  have ht : 0 < t := h.1
  have hk : 0 < depth t := zero_lt_one.trans (depth_gt h)
  have hd : HasDerivAt depth (-(t⁻¹)) t := by
    exact (Real.hasDerivAt_log ht.ne').const_sub 1
  have hh : HasDerivAt (fun u => u * depth u) (depth t - 1) t := by
    convert (hasDerivAt_id' t).mul hd using 1
    field_simp
    ring
  have hh' := (hh.sqrt (by positivity)).inv (by positivity)
  rw [Real.sq_sqrt (by positivity)] at hh'
  exact hh'

def differential (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (z.re • Complex.reCLM + z.re • Complex.reCLM) +
    (z.im • Complex.imCLM + z.im • Complex.imCLM)

theorem derivative_sq (z : ℂ) : HasFDerivAt (⇑Complex.normSq) (differential z) z :=
  (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
    (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)

def linear (z : ℂ) (a b : ℝ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + (b • differential z).smulRight z

theorem derivative {z : ℂ} (h : z ∈ disk) :
    HasFDerivAt radial (linear z (scale (Complex.normSq z)) (slope (Complex.normSq z))) z :=
  ((derivative_scale h).comp_hasFDerivAt z (derivative_sq z)).smul (hasFDerivAt_id z)

theorem linear_det (z : ℂ) (a b : ℝ) :
    (linear z a b).det = a ^ 2 + 2 * a * b * Complex.normSq z := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    linear,differential, Complex.normSq_apply]
  ring

theorem radial_det {z : ℂ} (h : z ∈ disk) :
    width z ^ 2 * (fderiv ℝ radial z).det = 1 := by
  rw [(derivative h).fderiv,linear_det,width,mul_pow,← Complex.normSq_eq_norm_sq]
  have ht := h.1
  have hk := zero_lt_one.trans (depth_gt h)
  unfold scale slope
  rw [inv_pow,Real.sq_sqrt (by positivity)]
  generalize Complex.normSq z = t at *
  generalize depth t = k at *
  have hs : Real.sqrt (t * k) ^ 2 = t * k := Real.sq_sqrt (by positivity)
  have h₁ : 0 < Real.sqrt (t * k) := by positivity
  generalize Real.sqrt (t * k) = s at *
  field_simp
  ring_nf
  nlinarith

end Poincare
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
