import Papers.WP.Proof.Geometry.ActualUniformInjectivity.OldProjection.Speed
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.Segments

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Original projected-path length, not a replacement covering metric. -/
theorem old_projection_curve_length (alpha : ℝ→ℂ) (ha : ContDiff ℝ 1 alpha)
    (hu : ∀t, 0<(alpha t).im) :
    curveLength (actualWeight C) (oldProjection C∘alpha)=
      ∫⁻t in Icc (0:ℝ) 1, ENNReal.ofReal
        (Real.sqrt (oldWeight C (alpha t))*‖fderiv ℝ alpha t 1‖) := by
  unfold curveLength
  exact setLIntegral_congr_fun measurableSet_Icc fun t _ =>
    congrArg ENNReal.ofReal (old_projection_curve_speed C alpha ha hu t)

/-- Any original upstairs global C1 competitor bounds the SAME actual
new path-infimum, even when no ONE chosen old chart contains its image. -/
theorem intrinsicEDist_le_old_projection_integral (alpha : ℝ→ℂ) (ha : ContDiff ℝ 1 alpha)
    (hu : ∀t, 0<(alpha t).im) :
    intrinsicEDist (actualWeight C) (oldProjection C (alpha 0)) (oldProjection C (alpha 1))≤
      ∫⁻t in Icc (0:ℝ) 1, ENNReal.ofReal
        (Real.sqrt (oldWeight C (alpha t))*‖fderiv ℝ alpha t 1‖) :=
  (intrinsicEDist_le_curveLength (actualWeight C) (old_projection_curve_c1 C alpha ha hu) rfl rfl).trans_eq
    (old_projection_curve_length C alpha ha hu)

/-- A whole upper-plane coordinate window yields an actual path bound,
independent of the source's arbitrary chosen covering-chart radii. -/
theorem old_projection_straight_bound (z0 z1 : ℂ) (R M : ℝ)
    (hu : ∀z : ℂ, ‖z-z0‖≤R → 0<z.im)
    (hM : ∀z : ℂ, ‖z-z0‖≤R → oldWeight C z≤M)
    (hz : ‖z1-z0‖≤R) :
    intrinsicEDist (actualWeight C) (oldProjection C z0) (oldProjection C z1)≤
      ENNReal.ofReal (Real.sqrt M*‖z1-z0‖) := by
  have hr (t : ℝ) : ‖flatSegment z0 z1 t-z0‖≤R := (flatSegment_stays z0 z1 t).trans hz
  have h := intrinsicEDist_le_old_projection_integral C (flatSegment z0 z1)
    (flatSegment_c1 z0 z1) (fun t => hu _ (hr t))
  rw [flatSegment_zero,flatSegment_one] at h
  apply h.trans
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),←flatSegment_length z0 z1,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  dsimp only
  rw [←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hM _ (hr t))) (norm_nonneg _))
end WP.V5.Spectral.UniformInjectivityPath
