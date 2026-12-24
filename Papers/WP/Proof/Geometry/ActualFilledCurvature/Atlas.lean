import Papers.WP.Proof.Geometry.ActualFilledCurvature.Templates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledCurvature
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledCapWeight
open WP.V5.Geometry.ConformalNormal Set Filter IsManifold
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Actual preferred-chart curvature is independent of the original
chart chosen on the FULL overlap, derived from the actual coefficient
cocycle and analytic transition. No curvature invariance is an input. -/
theorem actual_original_chart_curvature_invariant (p q : FilledPoint C.lift.group) (z : ℂ)
    (hz : z∈((chartAt ℂ p).symm.trans (chartAt ℂ q)).source) :
    -euclideanLaplacian (fun t => Real.log (pointCoefficient C p t)) z/
        (2*pointCoefficient C p z) =
      -euclideanLaplacian (fun t => Real.log (pointCoefficient C q t))
        ((chartAt ℂ q) ((chartAt ℂ p).symm z))/
        (2*pointCoefficient C q ((chartAt ℂ q) ((chartAt ℂ p).symm z))) := by
  let g := (chartAt ℂ p).symm.trans (chartAt ℂ q)
  have hg : AnalyticAt ℂ g z :=
    ((filled_transition C.lift.group (chartAt ℂ p) (chartAt ℂ q)
      (chart_mem_atlas ℂ p) (chart_mem_atlas ℂ q)).contDiffAt (g.open_source.mem_nhds hz)).analyticAt
  have hpt : z∈(chartAt ℂ p).target := hz.1
  have hqt : g z∈(chartAt ℂ q).target := (chartAt ℂ q).map_source hz.2
  have hcoef := pointCoefficient_transition C p q z hz
  have hg0 : deriv g z≠0 := by
    intro he
    change pointCoefficient C p z = pointCoefficient C q (g z)*‖deriv g z‖^2 at hcoef
    have hw0 : pointCoefficient C p z=0 := by simpa only [he,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] using hcoef
    exact (pointCoefficient_positive C p z hpt).ne' hw0
  have hW : ContDiffAt ℝ 2 (pointCoefficient C q) (g z) :=
    ((pointCoefficient_smoothOn C q).contDiffAt ((chartAt ℂ q).open_target.mem_nhds hqt)).of_le (by simp)
  have hidentity : pointCoefficient C p =ᶠ[𝓝 z]
      (fun t => pointCoefficient C q (g t)*‖deriv g t‖^2) := by
    filter_upwards [g.open_source.mem_nhds hz] with t ht
    exact pointCoefficient_transition C p q t ht
  exact coefficient_curvature_change (pointCoefficient C p) (pointCoefficient C q) g z hg hg0
    hW (pointCoefficient_positive C q (g z) hqt) hidentity

omit C in
/-- Uniform cap bound in ANY actual original chart meeting that cap,
transported along its genuine analytic overlap, also at the filled zero. -/
theorem actual_original_center_curvature_uniform : ∃K:ℝ,0<K ∧
    ∀(Gamma' : SurfaceGroup)(n' : ℕ)(C:LabelledCuspGeometry Gamma' n'),
      letI : DiscreteTopology C.lift.group := C.discrete
      letI : IsCancelSMul C.lift.group ℍ := C.free
      ∀(c:WP.Geometry.HyperbolicCusps.ParabolicCuspClass C.lift.group)
        (p:FilledPoint C.lift.group) (z:ℂ),
      z∈((chartAt ℂ p).symm.trans (centerFilledChart C.lift.group c)).source →
      |-euclideanLaplacian (fun t => Real.log (pointCoefficient C p t)) z/
        (2*pointCoefficient C p z)|≤K := by
  obtain ⟨K,hK,hbound⟩ := fixed_stock_center_curvature_bound
  refine ⟨K,hK,?_⟩
  intro Gamma' n' C
  have : DiscreteTopology C.lift.group := C.discrete
  have : IsCancelSMul C.lift.group ℍ := C.free
  intro c p z hz
  have h := actual_original_chart_curvature_invariant C p (newPoint C.lift.group c) z hz
  rw [h]
  change z∈(chartAt ℂ p).target ∧ (chartAt ℂ p).symm z∈(centerFilledChart C.lift.group c).source at hz
  have hmem := (centerFilledChart C.lift.group c).map_source hz.2
  change (centerFilledChart C.lift.group c) ((chartAt ℂ p).symm z)∈(centerFilledChart C.lift.group c).target at hmem
  have hnorm : ‖(centerFilledChart C.lift.group c) ((chartAt ℂ p).symm z)‖≤fillRadius :=
    le_of_lt (by simpa only [centerFilledChart_target,mem_ofPred_eq] using hmem)
  exact hbound _ hnorm
end WP.V5.Spectral.FilledCurvature
