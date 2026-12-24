import Papers.WP.Proof.Geometry.ActualUniformInjectivity.LocalModels.ThinCover
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.Elementary

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction
open Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology ContDiff
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- An actual global C1 coordinate curve staying in ONE original chart
is a competitor in the SAME first-chart path-infimum definition. -/
theorem original_chart_curve_c1 (p : FilledPoint C.lift.group) (alpha : ℝ→ℂ)
    (ha : ContDiff ℝ 1 alpha) (hr : ∀t, alpha t ∈ (chartAt ℂ p).target) :
    IsC1Curve (actualAtlas C) ((chartAt ℂ p).symm ∘ alpha) := by
  refine ⟨(chartAt ℂ p).continuousOn_symm.comp_continuous ha.continuous hr,?_⟩
  intro i
  let g := (chartAt ℂ p).symm.trans ((actualAtlas C).chart i)
  have hc : ContDiffOn ℂ 1 g g.source :=
    (filled_transition C.lift.group (chartAt ℂ p) ((actualAtlas C).chart i)
      (chart_mem_atlas ℂ p) ((actualAtlas C).mem_atlas i)).of_le (by simp)
  change ContDiffOn ℝ 1 (g ∘ alpha) _
  apply (hc.restrict_scalars ℝ).comp ha.contDiffOn
  intro t ht
  exact ⟨hr t,ht⟩

/-- The actual coefficient cocycle calibrates the original Nat.find
speed in ANY preferred chart, before choosing a path or a metric bound. -/
theorem original_chart_curve_speed (p : FilledPoint C.lift.group) (alpha : ℝ→ℂ)
    (ha : ContDiff ℝ 1 alpha) (hr : ∀t, alpha t ∈ (chartAt ℂ p).target) (t : ℝ) :
    curveSpeed (actualWeight C) ((chartAt ℂ p).symm ∘ alpha) t =
      Real.sqrt (pointCoefficient C p (alpha t))*‖fderiv ℝ alpha t 1‖ := by
  let gamma := (chartAt ℂ p).symm ∘ alpha
  let i := chartIndex (actualAtlas C) (gamma t)
  let q := chartBase C i
  let g := (chartAt ℂ p).symm.trans (chartAt ℂ q)
  have hmem : alpha t ∈ g.source := ⟨hr t,chartIndex_mem (actualAtlas C) (gamma t)⟩
  have hg : DifferentiableAt ℂ g (alpha t) :=
    ((filled_transition C.lift.group (chartAt ℂ p) (chartAt ℂ q)
      (chart_mem_atlas ℂ p) (chart_mem_atlas ℂ q)).contDiffAt
      (g.open_source.mem_nhds hmem)).differentiableAt (by simp)
  have hd := (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t
    ((ha.differentiable (by norm_num) t).hasFDerivAt)
  have hder : fderiv ℝ ((chartAt ℂ q) ∘ gamma) t 1 =
      deriv g (alpha t)*fderiv ℝ alpha t 1 := by
    change fderiv ℝ (g ∘ alpha) t 1 = _
    rw [hd.fderiv]
    change fderiv ℝ alpha t 1 * deriv g (alpha t) = _
    exact mul_comm _ _
  have hcoef := pointCoefficient_transition C p q (alpha t) hmem
  have hq : 0 < pointCoefficient C q ((chartAt ℂ q) (gamma t)) :=
    pointCoefficient_positive C q _ ((chartAt ℂ q).map_source (chartIndex_mem (actualAtlas C) (gamma t)))
  have hp : 0 < pointCoefficient C p (alpha t) := pointCoefficient_positive C p _ (hr t)
  have hs : Real.sqrt (pointCoefficient C q ((chartAt ℂ q) (gamma t)))*‖deriv g (alpha t)‖ =
      Real.sqrt (pointCoefficient C p (alpha t)) := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hq.le,Real.sq_sqrt hp.le]
    exact hcoef.symm
  change Real.sqrt (pointCoefficient C q ((chartAt ℂ q) (gamma t)))*
    ‖fderiv ℝ ((chartAt ℂ q) ∘ gamma) t 1‖ = _
  rw [hder,norm_mul,←mul_assoc,hs]
end WP.V5.Spectral.UniformInjectivityPath
