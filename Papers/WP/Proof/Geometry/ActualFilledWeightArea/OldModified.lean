import Papers.WP.Proof.Geometry.ActualFilledWeightArea.OldCoordinates
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Whole

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.ModifiedArea WP.V5.Spectral.FilledWeightCocycle
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Manifold
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

lemma old_coordinate_measure_eq (p : OrbitSurface C.lift.group) :
    ((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (oldWeight C z))).restrict (chartAt ℂ p).target =
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (1/z.im^2))).restrict (chartAt ℂ p).target).withDensity
        (fun z => ENNReal.ofReal (oldModifiedFactor C (OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)))) := by
  have hF : Measurable (fun z : ℂ => ENNReal.ofReal
      (oldModifiedFactor C (OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)))) :=
    ((oldModifiedFactor_smooth C).continuous.measurable.comp
      ((OrbitSurface.measurable_projection C.lift.group).comp original_ofComplex_measurable)).ennreal_ofReal
  have heq : (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (oldWeight C z)) =
      ((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (1/z.im^2))).withDensity
        (fun z => ENNReal.ofReal (oldModifiedFactor C (OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)))) := by
    rw [←withDensity_mul _ (by fun_prop) hF]
    apply withDensity_congr_ae
    filter_upwards with z
    change ENNReal.ofReal (oldWeight C z) = ENNReal.ofReal (1/z.im^2) * _
    rw [←ENNReal.ofReal_mul (show (0:ℝ) ≤ 1/z.im^2 by positivity)]
    apply congrArg ENNReal.ofReal
    unfold oldWeight
    ring
  rw [heq,restrict_withDensity (chartAt ℂ p).open_target.measurableSet]

lemma modified_old_chart_measurePreserving (p : OrbitSurface C.lift.group) :
    MeasurePreserving (fun z : ℂ => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z))
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (oldWeight C z))).restrict (chartAt ℂ p).target)
      ((modifiedOldMeasure C).restrict (chartAt ℂ p).source) := by
  let f : ℂ → OrbitSurface C.lift.group := fun z => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)
  let w : OrbitSurface C.lift.group → ℝ≥0∞ := fun q => ENNReal.ofReal (oldModifiedFactor C q)
  have hf : Measurable f := (OrbitSurface.measurable_projection C.lift.group).comp original_ofComplex_measurable
  have hw : Measurable w := (oldModifiedFactor_smooth C).continuous.measurable.ennreal_ofReal
  refine ⟨hf,?_⟩
  rw [old_coordinate_measure_eq C p]
  change Measure.map f
    ((((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (1/z.im^2))).restrict (chartAt ℂ p).target).withDensity (w ∘ f)) = _
  rw [map_density_comp _ f hf w hw,(original_old_chart_measurePreserving C.lift.group p).map_eq,
    ←restrict_withDensity (chartAt ℂ p).open_source.measurableSet,modified_old_measure_eq_smooth_density C]

/-- Exact local realization of the EXISTING full modified measure in every
ORIGINAL old filled chart. All physical cusp/collar densities are those
already constructed; no metric-area compatibility field is introduced. -/
theorem original_old_filled_chart_measurePreserving (p : OrbitSurface C.lift.group) :
    MeasurePreserving (oldFilledChart C.lift.group p).symm
      (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (oldWeight C z))).restrict
        (oldFilledChart C.lift.group p).target)
      ((filledModifiedMeasure C).restrict (oldFilledChart C.lift.group p).source) := by
  let f : ℂ → OrbitSurface C.lift.group := fun z => OrbitSurface.projection C.lift.group (UpperHalfPlane.ofComplex z)
  have hf : Measurable f := (OrbitSurface.measurable_projection C.lift.group).comp original_ofComplex_measurable
  have ho := (continuous_oldPoint C.lift.group).measurable
  have hfun : ((oldFilledChart C.lift.group p).symm : ℂ → FilledPoint C.lift.group) = oldPoint C.lift.group ∘ f := by
    funext z
    rw [oldFilledChart_symm_apply,oldChart_inverse]
    rfl
  have hpre : oldPoint C.lift.group ⁻¹' (oldFilledChart C.lift.group p).source = (chartAt ℂ p).source := by
    ext q
    exact oldPoint_mem_oldChart_source C.lift.group p q
  refine ⟨by rw [hfun];exact ho.comp hf,?_⟩
  rw [hfun,oldFilledChart_target,←Measure.map_map ho hf,(modified_old_chart_measurePreserving C p).map_eq,
    filledModifiedMeasure,Measure.restrict_map ho (oldFilledChart C.lift.group p).open_source.measurableSet,hpre]
end WP.V5.Spectral.FilledWeightArea
