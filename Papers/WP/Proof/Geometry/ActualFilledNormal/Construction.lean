import Papers.WP.Proof.Geometry.ActualFilledNormal.Geometry
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.Standard

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.MeasuredGeometry Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff ENNReal
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
local instance : CompactSpace (FilledPoint C.lift.group) := normal_source_filling_compact C

/-- The SAME concrete point space/measure/root, with a metric supplied as
an OUTPUT variable. Its original topology and properness are explicit
normal laws; the area remains the already constructed original weight. -/
def pointedFromMetric (m:MetricSpace (FilledPoint C.lift.group))
    (hm:m.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (FilledPoint C.lift.group)))
    (hp:@ProperSpace (FilledPoint C.lift.group) m.toPseudoMetricSpace) (p:FilledPoint C.lift.group) : ProperPointedMeasured where
  Carrier := FilledPoint C.lift.group
  metric := m
  measurable := inferInstance
  borel := @BorelSpace.mk (FilledPoint C.lift.group) m.toUniformSpace.toTopologicalSpace
    (inferInstance:MeasurableSpace (FilledPoint C.lift.group))
    (congrArg (fun t:TopologicalSpace (FilledPoint C.lift.group)=>@borel (FilledPoint C.lift.group) t) hm.symm)
  root := p
  measure := areaMeasure (actualWeight C)
  proper := hp
  locallyFinite := by infer_instance

/-- The exact approved general background is consumed INTERNALLY.
These named construction DATA legitimately inherit that ordinary proof;
public clean existence is stated separately below. -/
@[reducible] def sourcePointed (p:FilledPoint C.lift.group) : ProperPointedMeasured :=
  actualPointed C Classical.smooth_compact_metric_dictionary p

@[reducible] def sourceGeometry (p:FilledPoint C.lift.group) : SmoothRealization (sourcePointed C p) :=
  actualGeometry C Classical.smooth_compact_metric_dictionary p

/-- Actual source realization with NO caller metric/geometry/result
parameter. Its public TYPE contains only output metric/G variables and
OWN source data; the classical construction is confined to the proof. -/
theorem exists_actual_filled_normal_geometry (p:FilledPoint C.lift.group) :
    ∃(m:MetricSpace (FilledPoint C.lift.group))
      (hm:m.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (FilledPoint C.lift.group)))
      (hp:@ProperSpace (FilledPoint C.lift.group) m.toPseudoMetricSpace)
      (G:SmoothRealization (pointedFromMetric C m hm hp p)),
      HEq G.charts (inferInstance:ChartedSpace ℂ (FilledPoint C.lift.group)) ∧
      HEq G.atlas (actualAtlas C) ∧ HEq G.weight (actualWeight C) ∧
      (pointedFromMetric C m hm hp p).measure=ModifiedArea.filledModifiedMeasure C ∧
      ∀q r:FilledPoint C.lift.group,
        ENNReal.ofReal (@dist _ m.toDist q r)=intrinsicEDist (actualWeight C) q r := by
  let h := Classical.smooth_compact_metric_dictionary
  let m := weightedMetric h (FilledPoint C.lift.group) (actualAtlas C) (actualWeight C) (actualWeight_smooth C)
  have hm : m.toUniformSpace.toTopologicalSpace=(inferInstance:TopologicalSpace (FilledPoint C.lift.group)) := rfl
  have hp : @ProperSpace (FilledPoint C.lift.group) m.toPseudoMetricSpace :=
    weightedMetric_proper h _ _ _ _
  refine ⟨m,hm,hp,actualGeometry C h p,HEq.rfl,HEq.rfl,HEq.rfl,?_,?_⟩
  · exact actual_weight_area_eq_modified_measure C
  · exact (actualGeometry C h p).metric_eq
end WP.V5.Spectral.ActualFilledNormal
