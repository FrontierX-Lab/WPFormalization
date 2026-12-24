import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.ChartSpeed

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal
open Set Filter IsManifold
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff
variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Pointwise first-chart calibration only requires a genuine local
chart at the actual point. A global curve need not stay inside one of the
arbitrarily small originally chosen covering charts. -/
theorem curve_speed_at_original_chart (gamma : ℝ→FilledPoint C.lift.group)
    (t : ℝ) (p : FilledPoint C.lift.group) (hcont : ContinuousAt gamma t)
    (hp : gamma t∈(chartAt ℂ p).source)
    (hder : DifferentiableAt ℝ ((chartAt ℂ p)∘gamma) t) :
    curveSpeed (actualWeight C) gamma t=
      Real.sqrt (pointCoefficient C p ((chartAt ℂ p) (gamma t)))*
        ‖fderiv ℝ ((chartAt ℂ p)∘gamma) t 1‖ := by
  let q := chartBase C (chartIndex (actualAtlas C) (gamma t))
  let g := (chartAt ℂ p).symm.trans (chartAt ℂ q)
  let beta := (chartAt ℂ p)∘gamma
  have hq : gamma t∈(chartAt ℂ q).source := chartIndex_mem (actualAtlas C) (gamma t)
  have hmem : beta t∈g.source := by
    refine ⟨(chartAt ℂ p).map_source hp,?_⟩
    change (chartAt ℂ p).symm ((chartAt ℂ p) (gamma t))∈(chartAt ℂ q).source
    rwa [(chartAt ℂ p).left_inv hp]
  have hg : DifferentiableAt ℂ g (beta t) :=
    ((filled_transition C.lift.group (chartAt ℂ p) (chartAt ℂ q)
      (chart_mem_atlas ℂ p) (chart_mem_atlas ℂ q)).contDiffAt
        (g.open_source.mem_nhds hmem)).differentiableAt (by simp)
  have heq : ((chartAt ℂ q)∘gamma)=ᶠ[𝓝 t](g∘beta) := by
    filter_upwards [hcont.eventually ((chartAt ℂ p).open_source.mem_nhds hp)] with s hs
    change (chartAt ℂ q) (gamma s)=(chartAt ℂ q) ((chartAt ℂ p).symm ((chartAt ℂ p) (gamma s)))
    rw [(chartAt ℂ p).left_inv hs]
  have hd := (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t hder.hasFDerivAt
  have hfd : fderiv ℝ ((chartAt ℂ q)∘gamma) t 1=deriv g (beta t)*fderiv ℝ beta t 1 := by
    rw [heq.fderiv_eq,hd.fderiv]
    change fderiv ℝ beta t 1*deriv g (beta t)=_
    exact mul_comm _ _
  have hcoef := pointCoefficient_transition C p q (beta t) hmem
  have hval : (chartAt ℂ q) ((chartAt ℂ p).symm (beta t))=(chartAt ℂ q) (gamma t) := by
    change (chartAt ℂ q) ((chartAt ℂ p).symm ((chartAt ℂ p) (gamma t)))=_
    rw [(chartAt ℂ p).left_inv hp]
  rw [hval] at hcoef
  have hp0 := pointCoefficient_positive C p (beta t) ((chartAt ℂ p).map_source hp)
  have hq0 := pointCoefficient_positive C q _ ((chartAt ℂ q).map_source hq)
  have hs : Real.sqrt (pointCoefficient C q ((chartAt ℂ q) (gamma t)))*‖deriv g (beta t)‖=
      Real.sqrt (pointCoefficient C p (beta t)) := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hq0.le,Real.sq_sqrt hp0.le]
    exact hcoef.symm
  change Real.sqrt (pointCoefficient C q ((chartAt ℂ q) (gamma t)))*
    ‖fderiv ℝ ((chartAt ℂ q)∘gamma) t 1‖=_
  rw [hfd,norm_mul,←mul_assoc,hs]
  rfl

/-- Literal old upper-plane projection into the sole filled carrier. -/
def oldProjection (z : ℂ) : FilledPoint C.lift.group :=
  oldPoint C.lift.group (OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z))

lemma oldProjection_analyticAt (z : ℂ) (hz : 0<z.im) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (oldProjection C) z :=
  (oldPoint_analytic C.lift.group _).comp z
    ((OrbitSurface.analytic_projection C.lift.group _).comp z (UpperHalfPlane.contMDiffAt_ofComplex hz))

/-- An actual whole-real-line C1 curve upstairs projects to a genuine
competitor in the original new length definition; no fixed chosen chart
radius or finite-area covering assertion is used. -/
theorem old_projection_curve_c1 (alpha : ℝ→ℂ) (ha : ContDiff ℝ 1 alpha)
    (hupper : ∀t, 0<(alpha t).im) : IsC1Curve (actualAtlas C) (oldProjection C∘alpha) := by
  have hcont : Continuous (oldProjection C∘alpha) := continuous_iff_continuousAt.mpr fun t =>
    (oldProjection_analyticAt C (alpha t) (hupper t)).continuousAt.comp ha.continuous.continuousAt
  refine ⟨hcont,?_⟩
  intro i t ht
  let p := chartBase C i
  have hmem : oldProjection C (alpha t)∈(chartAt ℂ p).source := ht
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      ((chartAt ℂ p)∘oldProjection C) (alpha t) :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hmem).comp (alpha t)
      (oldProjection_analyticAt C (alpha t) (hupper t))
  have hr : ContDiffAt ℝ 1 ((chartAt ℂ p)∘oldProjection C) (alpha t) :=
    (((contMDiffAt_iff_contDiffAt).mp hc).of_le (by simp)).restrict_scalars ℝ
  exact (hr.comp t ha.contDiffAt).contDiffWithinAt
end WP.V5.Spectral.UniformInjectivityPath
