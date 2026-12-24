import Papers.WP.Proof.Geometry.ActualFilledCuspMeasure.Filled
import Papers.WP.Proof.Geometry.ActualFilledCuspMeasure.Bound

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- Genuine square-integrability on the sole original filling, for the
explicit physical cusp density. The measure and extension are constructed;
no H1/capacity/continuity at the filled center is asserted by this L2 fact. -/
theorem filled_memLp (e:ℝ) (he:0<e) (heq:e≤1/4)
    (f:OrbitSurface C.lift.group→ℂ) (hf:MemLp f 2 (OrbitSurface.area C.lift.group)):
    MemLp (extendFunction C f) 2 (filledMeasure C e he):=by
  rw [filledMeasure,(oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.memLp_map_measure_iff]
  have hext:extendFunction C f ∘ oldPoint C.lift.group=f:=by
    funext x
    exact extendFunction_old C f x
  rw [hext]
  exact regularized_memLp C e he heq f hf

/-- Actual source cusp regularization norm inequality for the concrete
measure on the SOLE filled surface. Its old core is retained exactly, so
there is no assumed old/new norm comparison or arbitrary replacement law. -/
theorem actual_filled_cusp_norm_control
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (f:ActualPDE.Surface C.lift.group→ℂ)
    (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f):
    (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group) ≤
      9*(∫⁻x,ENNReal.ofReal (‖extendFunction C f x‖^2)
        ∂filledMeasure C normInnerCut normInnerCut_pos)+
      8*WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f):=by
  have hfc:Measurable f:=(WP.V5.Stage1.FermiCollar.actual_complex_surface_continuous
    C.lift.group f (hf.1.of_le (by simp))).measurable
  have hext:Measurable (fun x=>ENNReal.ofReal (‖extendFunction C f x‖^2)):=
    ((extendFunction_measurable C f hfc).norm.pow_const 2).ennreal_ofReal
  rw [filledMeasure_lintegral C normInnerCut normInnerCut_pos _ hext]
  simp_rw [extendFunction_old C f]
  have hnorm:=actual_uniform_cusp_norm_control C hG f hf
  apply hnorm.trans
  gcongr
  exact core_measure_le_regularized C normInnerCut normInnerCut_pos

end WP.V5.Spectral.FilledCuspMeasure
