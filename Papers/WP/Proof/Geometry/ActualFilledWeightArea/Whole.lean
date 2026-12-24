import Papers.WP.Proof.Geometry.ActualFilledWeightArea.CenterCoordinates
import Papers.WP.Proof.Geometry.ActualFilledWeightArea.ChartCells

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledWeightArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.ModifiedArea WP.V5.Geometry.ConformalNormal
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- Every entry of the constructed atlas realizes the original modified
measure on its FULL original source and target, including cusp centers. -/
theorem actual_chart_area_map (i : ℕ) :
    Measure.map ((actualAtlas C).chart i).symm
      ((coordinateArea (actualWeight C) i).restrict ((actualAtlas C).chart i).target) =
      (filledModifiedMeasure C).restrict ((actualAtlas C).chart i).source := by
  change Measure.map (chartAt ℂ (chartBase C i)).symm
    (((volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal
      (pointCoefficient C (chartBase C i) z))).restrict (chartAt ℂ (chartBase C i)).target) =
      (filledModifiedMeasure C).restrict (chartAt ℂ (chartBase C i)).source
  generalize chartBase C i = p
  cases p with
  | inl q => exact (original_old_filled_chart_measurePreserving C q).map_eq
  | inr c =>
    let j := (sourceCuspEquiv C).symm c
    have hj : sourceCuspEquiv C j = c := (sourceCuspEquiv C).apply_symm_apply c
    have h := original_center_filled_chart_map C j
    rw [hj] at h
    exact h

/-- The area DERIVED from the actual smooth conformal coefficients equals
exactly the previously constructed cap-and-collar modified measure. The
same FilledPoint carrier, original complex atlas, all original cusps and
all once-selected unoriented short classes are retained (also when n=0).
No metric-area equality, measure identification or tail bound is assumed. -/
theorem actual_weight_area_eq_modified_measure :
    areaMeasure (actualWeight C) = filledModifiedMeasure C :=
  derived_area_eq_of_local_maps (actualAtlas C) (actualWeight C)
    (filledModifiedMeasure C) (actual_chart_area_map C)
end WP.V5.Spectral.FilledWeightArea
