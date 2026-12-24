import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.PointMeasurable
import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.GraphAE

/-! Genuine probability and full support for the literal coupled-point map.
The Borel-map image argument is proved by graph-fibre disintegration: no
measurability of existential tree-isomorphism predicates is assumed. -/
noncomputable section
namespace WP.V5.Brownian.BC.AreaPointAugmentation
open Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal MeasureTheory Set Filter
open WP.V5.Brownian.BC.Geometry CyclicReroot

abbrev JointCarrier := MarkedCode × FiniteForestSeed

def augmentJoint (J : Measure JointCarrier) : Measure JointCarrier :=
  (J.prod triangleProbability).map augmentPoints

theorem augmentJoint_probability (J : Measure JointCarrier) [IsProbabilityMeasure J] :
    IsProbabilityMeasure (augmentJoint J) := by
  let := triangleProbability_probability
  unfold augmentJoint
  exact (Measure.isProbabilityMeasure_map_iff measurable_augmentPoints.aemeasurable).mpr
    inferInstance

/-- All same-tree/angle/lambda/vertex/corner witnesses remain valid. The
literal forced rotation provides the added point equality almost surely. -/
theorem actual_augmentJoint_full_support (J : Measure JointCarrier) [IsProbabilityMeasure J]
    (hb : ∀ᵐ p ∂J, FiniteMarkedForestBaseRepresents p.1 p.2) :
    ∀ᵐ p ∂augmentJoint J, FiniteMarkedForestRepresents p.1 p.2 := by
  let := triangleProbability_probability
  let := nonempty_of_isProbabilityMeasure (J.prod triangleProbability)
  have hm : (J.prod triangleProbability).map Prod.fst = J := by
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hbase : ∀ᵐ p ∂J.prod triangleProbability,
      FiniteMarkedForestBaseRepresents p.1.1 p.1.2 := by
    have hs : ∀ᵐ q ∂(J.prod triangleProbability).map Prod.fst,
        FiniteMarkedForestBaseRepresents q.1 q.2 := by
      rw [hm]
      exact hb
    exact ae_of_ae_map (μ := J.prod triangleProbability)
      (f := Prod.fst) measurable_fst.aemeasurable hs
  have hfull : ∀ᵐ p ∂J.prod triangleProbability,
      FiniteMarkedForestRepresents (augmentPoints p).1 (augmentPoints p).2 :=
    hbase.mono (fun p hp => actual_full_point_representation_of_base _ _ hp p.2)
  exact ae_image_of_ae_comp (J.prod triangleProbability) augmentPoints
    measurable_augmentPoints _ hfull

end WP.V5.Brownian.BC.AreaPointAugmentation
