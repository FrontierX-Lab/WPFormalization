import Papers.WP.Proof.Geometry.ConformalMetricConstruction.Specification
import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.NPSTarget
import Mathlib.Topology.MetricSpace.Closeds

noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ENNReal ContDiff Manifold
namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

/-- Finiteness is OWN, using connectedness of the actual topology;
it is not another clause of the ordinary metric dictionary. -/
theorem edist_ne_top_of_preconnected {Y : Type*} [EMetricSpace Y]
    [PreconnectedSpace Y] (p q : Y) : edist p q ≠ ⊤ := by
  have hall : eball p ⊤ = univ :=
    (IsClopen.eq_univ ⟨isClosed_eball_top, isOpen_eball⟩ ⟨p, by simp [mem_eball]⟩)
  have hq : q ∈ eball p ⊤ := hall.symm ▸ mem_univ q
  exact (show edist p q < ⊤ by simpa only [mem_eball, edist_comm] using hq).ne

variable (h : SmoothCompactMetricTarget) (M : Type) [TopologicalSpace M]
  [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M] (A : CountableAtlas M)
  (w : AtlasWeight M A) (hw : SmoothWeight M w)

/-- The original topology is retained definitionally. -/
@[reducible] def weightedPseudoEMetric : PseudoEMetricSpace M :=
  PseudoEMetricSpace.ofEDistOfTopology (intrinsicEDist w) (intrinsicEDist_self w)
    (h M A w hw).1 (h M A w hw).2.1 (h M A w hw).2.2.1

/-- Positive definiteness is OWN from the preserved original T2 topology. -/
@[reducible] def weightedEMetric : EMetricSpace M :=
  letI := weightedPseudoEMetric h M A w hw
  EMetricSpace.ofT0PseudoEMetricSpace M

/-- The actual finite metric, on the SAME carrier and SAME original topology. -/
@[reducible] def weightedMetric : MetricSpace M :=
  letI := weightedEMetric h M A w hw
  EMetricSpace.toMetricSpace (edist_ne_top_of_preconnected)

theorem weightedMetric_topology :
    (weightedMetric h M A w hw).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace M) := rfl

theorem weightedMetric_edist (p q : M) :
    letI := weightedMetric h M A w hw
    edist p q = intrinsicEDist w p q := rfl

theorem weightedMetric_dist (p q : M) :
    letI := weightedMetric h M A w hw
    dist p q = (intrinsicEDist w p q).toReal := rfl

theorem weightedMetric_proper :
    letI := weightedMetric h M A w hw
    ProperSpace M := by
  let := weightedMetric h M A w hw
  infer_instance

theorem weightedMetric_complete :
    letI := weightedMetric h M A w hw
    CompleteSpace M := by
  let := weightedMetric h M A w hw
  infer_instance

include h hw in
theorem weightedMetric_geodesicallyComplete : GeodesicallyComplete w :=
  (h M A w hw).2.2.2

variable [MeasurableSpace M] [BorelSpace M] [MeasureTheory.IsLocallyFiniteMeasure (areaMeasure w)]

/-- No completion or new point carrier: root and area are the supplied
original point and the original computed areaMeasure. Local finiteness is
an ordinary property of this fixed measure, not a new area field. -/
@[reducible] def weightedMeasured (p : M) : WP.V5.MeasuredGeometry.ProperPointedMeasured where
  Carrier := M
  metric := weightedMetric h M A w hw
  measurable := inferInstance
  borel := inferInstance
  root := p
  measure := areaMeasure w
  proper := weightedMetric_proper h M A w hw
  locallyFinite := inferInstance

/-- The original charted-space record, original weights and original
derived area are retained; only the still-uninhabited ordinary target is
explicit here. This supplies no paper curvature or injectivity bound. -/
@[reducible] def weightedSmoothRealization (p : M) :
    SmoothRealization (weightedMeasured h M A w hw p) where
  charts := (inferInstance : ChartedSpace ℂ M)
  analytic := inferInstance
  atlas := A
  weight := w
  metric_eq := by
    let := weightedMetric h M A w hw
    intro p q
    exact (edist_dist p q).symm
  area_eq := rfl
  smooth := hw
  complete_geodesics := weightedMetric_geodesicallyComplete h M A w hw

theorem weightedMeasured_carrier (p : M) : (weightedMeasured h M A w hw p).Carrier = M := rfl

theorem weightedMeasured_root (p : M) : (weightedMeasured h M A w hw p).root = p := rfl

theorem weightedMeasured_measure (p : M) :
    (weightedMeasured h M A w hw p).measure = areaMeasure w := rfl

theorem weightedSmoothRealization_charts (p : M) :
    (weightedSmoothRealization h M A w hw p).charts =
      (inferInstance : ChartedSpace ℂ M) := rfl

theorem weightedSmoothRealization_weight (p : M) :
    (weightedSmoothRealization h M A w hw p).weight = w := rfl

end WP.V5.Geometry.ConformalNormal.MetricConstruction
