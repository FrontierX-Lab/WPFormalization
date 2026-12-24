import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.ChartSpeed

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

theorem original_chart_curve_length (p : FilledPoint C.lift.group) (alpha : ℝ→ℂ)
    (ha : ContDiff ℝ 1 alpha) (hr : ∀t, alpha t ∈ (chartAt ℂ p).target) :
    curveLength (actualWeight C) ((chartAt ℂ p).symm ∘ alpha) =
      ∫⁻t in Icc (0:ℝ) 1,
        ENNReal.ofReal (Real.sqrt (pointCoefficient C p (alpha t))*‖fderiv ℝ alpha t 1‖) := by
  unfold curveLength
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _ht
  exact congrArg ENNReal.ofReal (original_chart_curve_speed C p alpha ha hr t)

/-- A genuine whole-real-line C1 coordinate curve gives an upper bound
for the ORIGINAL actual path infimum, with its unchanged endpoints. -/
theorem intrinsicEDist_le_original_chart_integral (p : FilledPoint C.lift.group) (alpha : ℝ→ℂ)
    (ha : ContDiff ℝ 1 alpha) (hr : ∀t, alpha t ∈ (chartAt ℂ p).target) :
    intrinsicEDist (actualWeight C) ((chartAt ℂ p).symm (alpha 0))
      ((chartAt ℂ p).symm (alpha 1)) ≤
      ∫⁻t in Icc (0:ℝ) 1,
        ENNReal.ofReal (Real.sqrt (pointCoefficient C p (alpha t))*‖fderiv ℝ alpha t 1‖) := by
  exact (intrinsicEDist_le_curveLength (actualWeight C)
    (original_chart_curve_c1 C p alpha ha hr) rfl rfl).trans_eq
    (original_chart_curve_length C p alpha ha hr)

/-- Positive local tensor control bounds the actual global path distance;
there is no supplied local/global metric compatibility assertion. -/
theorem intrinsicEDist_le_chart_upper (p : FilledPoint C.lift.group) (alpha : ℝ→ℂ)
    (ha : ContDiff ℝ 1 alpha) (hr : ∀t, alpha t ∈ (chartAt ℂ p).target)
    (M : ℝ) (hM : ∀t∈Icc (0:ℝ) 1, pointCoefficient C p (alpha t) ≤ M) :
    intrinsicEDist (actualWeight C) ((chartAt ℂ p).symm (alpha 0))
      ((chartAt ℂ p).symm (alpha 1)) ≤
      ENNReal.ofReal (Real.sqrt M)*
        ∫⁻t in Icc (0:ℝ) 1, ENNReal.ofReal ‖fderiv ℝ alpha t 1‖ := by
  apply (intrinsicEDist_le_original_chart_integral C p alpha ha hr).trans
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM t ht)) (norm_nonneg _)
end WP.V5.Spectral.UniformInjectivityPath
