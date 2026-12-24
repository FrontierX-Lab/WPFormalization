import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassPointed
import Papers.WP.Proof.Geometry.ActualFilledNormal.Construction

/-! Exact finite-source agreement of the original path metric and area
on the very same completed carrier. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry

open WP.V5.Local.Representation (SurfaceGroup)
open WP.V5.Local.WPSource

/-- The arbitrary-area construction produces the very same path metric,
root and measure as the original finite WP construction. -/
theorem groupPointed_finite_measuredIsometry {G : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry G n) (p : FilledPoint C.lift.group) :
    letI : DiscreteTopology C.lift.group := C.discrete
    letI : IsCancelSMul C.lift.group ℍ := C.free
    RootedMeasuredIsometry (groupPointed C.lift.group p).toPointedMeasured
      (sourcePointed C p).toPointedMeasured := by
  let : DiscreteTopology C.lift.group := C.discrete
  let : IsCancelSMul C.lift.group ℍ := C.free
  let : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let X := groupPointed C.lift.group p
  let Y := sourcePointed C p
  have hd (x y : FilledPoint C.lift.group) :
      @edist (FilledPoint C.lift.group) Y.metric.toEDist x y =
      @edist (FilledPoint C.lift.group) X.metric.toEDist x y := by
    let : MetricSpace (FilledPoint C.lift.group) := Y.metric
    rw [show @edist (FilledPoint C.lift.group) Y.metric.toEDist x y =
        intrinsicEDist (actualWeight C) x y from
      (edist_dist x y).trans ((sourceGeometry C p).metric_eq x y)]
    exact (group_intrinsicEDist_eq_finite C x y).symm
  let e := @IsometryEquiv.mk (FilledPoint C.lift.group) (FilledPoint C.lift.group)
    X.metric.toPseudoMetricSpace.toPseudoEMetricSpace
    Y.metric.toPseudoMetricSpace.toPseudoEMetricSpace (Equiv.refl _) hd
  refine Exists.intro e ⟨?_,?_⟩
  · rfl
  · change Measure.map id (areaMeasure (groupActualWeight C.lift.group)) = areaMeasure (actualWeight C)
    rw [Measure.map_id,groupActualWeight_area_eq_filledModified C,actual_weight_area_eq_modified_measure C]

end WP.V5.Spectral.ActualFilledNormal
