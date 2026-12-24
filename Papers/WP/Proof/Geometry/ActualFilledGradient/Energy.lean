import Papers.WP.Proof.Geometry.ActualFilledGradient.Point
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.Whole

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledGradient
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.CuspRelative WP.V5.Spectral.ModifiedArea
open WP.V5.Spectral.FilledWeightArea WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Exact global conformal invariance on the SAME compactified source.
The derived weight-area is identified with the original modified measure;
its positive density then cancels the true inverse gradient factor.
No energy bound, compatibility result or summability is assumed, and
this equality is valid also when either side is infinite. -/
theorem actual_filled_dirichlet_energy (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet) :
    (∫⁻p,ENNReal.ofReal (actualFilledDensity C (extendFunction C f) p)
      ∂areaMeasure (actualWeight C)) =
      ∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
        ∂OrbitSurface.area C.lift.group := by
  rw [actual_weight_area_eq_modified_measure C,filledModifiedMeasure,
    (oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.lintegral_map]
  simp_rw [actual_filled_density_old C f hf]
  rw [modified_old_measure_eq_smooth_density C]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (oldModifiedFactor_smooth C).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
  apply lintegral_congr
  intro q
  change ENNReal.ofReal (oldModifiedFactor C q)*
    ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q/oldModifiedFactor C q)=_
  rw [ENNReal.ofReal_div_of_pos (oldModifiedFactor_positive C q)]
  exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (oldModifiedFactor_positive C q)).ne'
    ENNReal.ofReal_ne_top

/-- Finite original energy really yields finite energy in the original
whole filled atlas, with no loss of constant or complex multiplicity. -/
theorem actual_filled_energy_finite (f:OrbitSurface C.lift.group→ℂ)
    (hf:ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift C.lift.group f) UpperHalfPlane.upperHalfPlaneSet)
    (hE:(∫⁻q,ENNReal.ofReal (complexSurfaceGradientDensity C.lift.group f hf q)
      ∂OrbitSurface.area C.lift.group)<⊤) :
    (∫⁻p,ENNReal.ofReal (actualFilledDensity C (extendFunction C f) p)
      ∂areaMeasure (actualWeight C))<⊤ := by
  rw [actual_filled_dirichlet_energy C f hf]
  exact hE
end WP.V5.Spectral.FilledGradient
