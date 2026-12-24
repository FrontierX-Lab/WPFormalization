import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalClusterProperness

/-! Independent superposition law of the physical pants cluster. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact
open WP.Probability WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.ActualOrientedPrimitive WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof

open WP.External.PantsCluster Filter

def clusterMeasure (ξ : Measure ℝ≥0) : Measure ℝ≥0 :=
  PoissonCluster.indexedClusterMeasure originalClusterLength ξ

def clusterPointMeasure
    (ξ : PointMeasure ℝ≥0) : PointMeasure ℝ≥0 :=
  PoissonCluster.indexedClusterPointMeasure originalClusterLength length_measurable ξ
    cluster_kernel_uniform_bound cluster_kernel_proper

lemma clusterPointMeasure_toMeasure
    (ξ : PointMeasure ℝ≥0) :
    (clusterPointMeasure ξ).toMeasure=clusterMeasure ξ.toMeasure := rfl

lemma clusterPointMeasure_measurable :
    Measurable (clusterPointMeasure) :=
  PoissonCluster.indexedClusterPointMeasure_measurable originalClusterLength
    length_measurable cluster_kernel_uniform_bound cluster_kernel_proper

def clusterSuperposition
    (p : PointMeasure ℝ≥0 × PointMeasure ℝ≥0) : PointMeasure ℝ≥0 :=
  pointMeasureAdd p.1 (clusterPointMeasure p.2)

lemma clusterSuperposition_measurable :
    Measurable (clusterSuperposition) := by
  apply PoissonCluster.pointMeasure_measurable_of_prefix_counts
  intro b
  apply PoissonCluster.measurable_pointMeasure_prefix_count
  change Measurable (fun p : PointMeasure ℝ≥0 × PointMeasure ℝ≥0 =>
    p.1.toMeasure (Iic b)+(clusterPointMeasure p.2).toMeasure (Iic b))
  have he := PoissonCluster.pointMeasure_eval_measurable (Iic b) measurableSet_Iic
    (by rw [isClosed_Iic.closure_eq];exact PoissonCluster.isCompact_nnreal_prefix b)
  exact (he.comp measurable_fst).add
    (he.comp ((clusterPointMeasure_measurable).comp measurable_snd))

def clusterSuperpositionLaw
    (QN QP : ProbabilityMeasure (PointMeasure ℝ≥0)) : ProbabilityMeasure (PointMeasure ℝ≥0) :=
  ⟨((QN : Measure (PointMeasure ℝ≥0)).prod QP).map (clusterSuperposition),
    inferInstance⟩

lemma clusterSuperpositionLaw_toMeasure
    (QN QP : ProbabilityMeasure (PointMeasure ℝ≥0)) :
    (clusterSuperpositionLaw QN QP).toMeasure=
      ((QN : Measure (PointMeasure ℝ≥0)).prod QP).map (clusterSuperposition) := rfl

end WP.V5.Spectral.SchulzeExact
