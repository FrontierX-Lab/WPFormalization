import Papers.WP.Proof.External.Classical.CompactSmoothConformalMetric
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.ConditionalMetric

noncomputable section
set_option autoImplicit false
open scoped Topology ENNReal ContDiff Manifold
namespace WP.V5.Geometry.ConformalNormal.MetricConstruction.Standard
open WP.V5.MeasuredGeometry

variable (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  (A : CountableAtlas M) (w : AtlasWeight M A) (hw : SmoothWeight M w)

/-- The same actual path-inf metric; only the approved ordinary proof
supplies the metric laws. Its original topology is definitionally fixed. -/
@[reducible] def metric : MetricSpace M :=
  weightedMetric Classical.smooth_compact_metric_dictionary M A w hw

theorem metric_topology : (metric M A w hw).toUniformSpace.toTopologicalSpace =
    (inferInstance : TopologicalSpace M) := rfl

theorem metric_edist (p q : M) :
    letI := metric M A w hw
    edist p q = intrinsicEDist w p q := rfl

theorem metric_proper : letI := metric M A w hw; ProperSpace M :=
  weightedMetric_proper Classical.smooth_compact_metric_dictionary M A w hw

theorem metric_complete : letI := metric M A w hw; CompleteSpace M :=
  weightedMetric_complete Classical.smooth_compact_metric_dictionary M A w hw

variable [MeasurableSpace M] [BorelSpace M]
  [MeasureTheory.IsLocallyFiniteMeasure (areaMeasure w)]

/-- SAME M, original marked point, original Borel structure and original
computed areaMeasure. No arbitrary source measure or carrier is chosen. -/
@[reducible] def measured (p : M) : ProperPointedMeasured :=
  weightedMeasured Classical.smooth_compact_metric_dictionary M A w hw p

/-- The approved background is consumed internally. The supplied atlas,
weight and original complex structure are literal original data. -/
@[reducible] def smoothRealization (p : M) : SmoothRealization (measured M A w hw p) :=
  weightedSmoothRealization Classical.smooth_compact_metric_dictionary M A w hw p

theorem carrier (p : M) : (measured M A w hw p).Carrier = M := rfl

theorem root (p : M) : (measured M A w hw p).root = p := rfl

theorem measure (p : M) : (measured M A w hw p).measure = areaMeasure w := rfl

theorem charts (p : M) : (smoothRealization M A w hw p).charts =
    (inferInstance : ChartedSpace ℂ M) := rfl

theorem atlas (p : M) : (smoothRealization M A w hw p).atlas = A := rfl

theorem weight (p : M) : (smoothRealization M A w hw p).weight = w := rfl

end WP.V5.Geometry.ConformalNormal.MetricConstruction.Standard
