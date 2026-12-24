import Papers.WP.Proof.Geometry.ActualFilledGradient.Change

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledGradient
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspEuclideanArea
open Set Filter IsManifold
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The ACTUAL complex Dirichlet density is independent of the ORIGINAL
preferred chart on its full overlap. Both components, original function,
actual point diagram and actual metric coefficient are retained. -/
theorem actual_original_chart_energy_invariant (f:FilledPoint C.lift.group→ℂ)
    (p q:FilledPoint C.lift.group) (z:ℂ)
    (hz:z∈((chartAt ℂ p).symm.trans (chartAt ℂ q)).source)
    (hf:DifferentiableAt ℝ (fun w:ℂ=>f ((chartAt ℂ q).symm w))
      ((chartAt ℂ q) ((chartAt ℂ p).symm z))) :
    euclideanEnergy (fun w:ℂ=>f ((chartAt ℂ p).symm w)) z / pointCoefficient C p z =
      euclideanEnergy (fun w:ℂ=>f ((chartAt ℂ q).symm w))
        ((chartAt ℂ q) ((chartAt ℂ p).symm z)) /
        pointCoefficient C q ((chartAt ℂ q) ((chartAt ℂ p).symm z)) := by
  let g := (chartAt ℂ p).symm.trans (chartAt ℂ q)
  have hga : AnalyticAt ℂ g z :=
    ((filled_transition C.lift.group (chartAt ℂ p) (chartAt ℂ q)
      (chart_mem_atlas ℂ p) (chart_mem_atlas ℂ q)).contDiffAt (g.open_source.mem_nhds hz)).analyticAt
  have hcoef := pointCoefficient_transition C p q z hz
  have hpt : z∈(chartAt ℂ p).target := hz.1
  have hqt : g z∈(chartAt ℂ q).target := (chartAt ℂ q).map_source hz.2
  have hg0 : deriv g z≠0 := by
    intro he
    change pointCoefficient C p z=pointCoefficient C q (g z)*‖deriv g z‖^2 at hcoef
    rw [he,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),mul_zero] at hcoef
    exact (pointCoefficient_positive C p z hpt).ne' hcoef
  have hfun : (fun w:ℂ=>f ((chartAt ℂ p).symm w)) =ᶠ[𝓝 z]
      (fun w:ℂ=>f ((chartAt ℂ q).symm w)) ∘ g := by
    filter_upwards [g.open_source.mem_nhds hz] with t ht
    change t∈(chartAt ℂ p).target ∧ (chartAt ℂ p).symm t∈(chartAt ℂ q).source at ht
    change f ((chartAt ℂ p).symm t)=f ((chartAt ℂ q).symm ((chartAt ℂ q) ((chartAt ℂ p).symm t)))
    rw [(chartAt ℂ q).left_inv ht.2]
  exact weighted_energy_change _ _ _ _ g z hf hga.differentiableAt hg0
    (pointCoefficient_positive C q (g z) hqt) hcoef hfun
end WP.V5.Spectral.FilledGradient
