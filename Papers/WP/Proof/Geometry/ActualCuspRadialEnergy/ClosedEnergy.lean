import Papers.WP.Proof.Geometry.ActualCuspRadialEnergy.LocalEnergy
import Papers.WP.Proof.Geometry.ActualFiniteNeckDirichlet.ClosedGraphNeckEnergy

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- ALL original cusp radial energies are counted once and bounded by the
SAME actual closed differential graph and the original L2 representative.
The cusp count never multiplies the global energy. -/
theorem actual_closed_graph_all_cusps_radial_energy
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (e:ℝ) (he:0<e) (hes:e≤1/4) (Y:ℝ)
    (f:ActualPDE.Surface C.lift.group→ℂ)
    (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f):
    (∑j:Fin C.atlas.count,∫⁻p in parameterStrip e Y,
      ENNReal.ofReal (‖radialDerivative C.lift.group f (C.atlas.scaling j) Y p‖^2)) ≤
      WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f):=by
  rw [actual_smooth_closed_energy_eq_surface_integral C.lift.group hG f hf]
  exact all_cusps_radial_energy_bound C e he hes Y f (hf.1.of_le (by simp))

end WP.V5.Spectral.CuspRadialEnergy
