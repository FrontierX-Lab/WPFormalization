import Papers.WP.Proof.Geometry.ActualUniformInjectivity.LocalModels.CollarWindow
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Atlas

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open scoped UpperHalfPlane MatrixGroups ContDiff

/-- The SAME fixed stock coefficient bounds hold on genuine coordinate
windows around every point of any strictly inner closed disk. Constants
precede all surfaces and frames; only the explicit geometric margin
varies with the already fixed inner radius. -/
theorem fixed_stock_windows : ∃m M : ℝ, 0 < m ∧ 0 < M ∧
    ∀R : ℝ, R < fillRadius → ∃eta : ℝ, 0 < eta ∧
      ∀z0 z : ℂ, ‖z0‖ ≤ R → ‖z-z0‖ ≤ eta →
        ‖z‖ < fillRadius ∧ m ≤ centerWeight z ∧ centerWeight z ≤ M ∧
        ContDiffAt ℝ (⊤ : ℕ∞) centerWeight z := by
  obtain ⟨m,M,hm,hM,hbound⟩ := fixed_centerWeight_bounds
  refine ⟨m,M,hm,hM,?_⟩
  intro R hR
  refine ⟨(fillRadius-R)/2,by linarith,?_⟩
  intro z0 z hz0 hz
  have hn : ‖z‖ ≤ ‖z-z0‖+‖z0‖ := by
    calc
      ‖z‖ = ‖(z-z0)+z0‖ := congrArg norm (sub_add_cancel z z0).symm
      _ ≤ ‖z-z0‖+‖z0‖ := norm_add_le _ _
  have hinside : ‖z‖ < fillRadius := by linarith
  exact ⟨hinside,(hbound z hinside.le).1,(hbound z hinside.le).2,
    centerWeight_smoothAt z hinside.le⟩

/-- Actual original cusp-center charts on the SOLE filling, not an
arbitrary disk model or a newly postulated injectivity statement. The
complete disk window has the same uniform positive tensor bounds. -/
theorem actual_cusp_stock_windows : ∃m M : ℝ, 0 < m ∧ 0 < M ∧
    ∀R : ℝ, R < fillRadius → ∃eta : ℝ, 0 < eta ∧
      ∀(Gamma : SurfaceGroup)(n : ℕ)(C : LabelledCuspGeometry Gamma n),
        letI : DiscreteTopology C.lift.group := C.discrete
        letI : IsCancelSMul C.lift.group ℍ := C.free
        ∀(c : ParabolicCuspClass C.lift.group)(z0 z : ℂ),
          ‖z0‖ ≤ R → ‖z-z0‖ ≤ eta →
          z ∈ (chartAt ℂ (newPoint C.lift.group c)).target ∧
          m ≤ pointCoefficient C (newPoint C.lift.group c) z ∧
          pointCoefficient C (newPoint C.lift.group c) z ≤ M := by
  obtain ⟨m,M,hm,hM,hwin⟩ := fixed_stock_windows
  refine ⟨m,M,hm,hM,?_⟩
  intro R hR
  obtain ⟨eta,heta,hall⟩ := hwin R hR
  refine ⟨eta,heta,?_⟩
  intro Gamma n C
  have : DiscreteTopology C.lift.group := C.discrete
  have : IsCancelSMul C.lift.group ℍ := C.free
  intro c z0 z hz0 hz
  have h := hall z0 z hz0 hz
  refine ⟨?_,h.2.1,h.2.2.1⟩
  change z ∈ (centerFilledChart C.lift.group c).target
  rw [centerFilledChart_target]
  exact h.1
end WP.V5.Spectral.UniformInjectivity
