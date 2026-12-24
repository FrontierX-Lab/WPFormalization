import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.JointSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.AreaPointAugmentation.ForestRefresh
import Papers.WP.Proof.RandomGeometry.V5BCNative.TriangleCycle.Area
import Papers.WP.Proof.RandomGeometry.V5BCNative.PublishedFiniteAnySideBase.Published
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySidePriorProposal.Target

/-! OWN triangle-point augmentation of the independently published finite
BASE recipe. The original marked finite code, full root forest, all ports,
common positive lambda gauge and actual triangle points are retained. -/
noncomputable section
namespace WP.V5.Brownian.BC.AreaPointAugmentation
open Common VertexRoot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteAnySideBaseProposal MeasureTheory Set
open WP.V5.Brownian.BC.Geometry CyclicReroot

lemma augmentJoint_fst (J : Measure JointCarrier) :
    (augmentJoint J).map Prod.fst=(J.map Prod.fst).bind sourcePointKernel := by
  let := triangleProbability_probability
  rw [augmentJoint,Measure.map_map measurable_fst measurable_augmentPoints,
    product_map_as_bind _ _ _ (measurable_fst.comp measurable_augmentPoints)]
  exact (bind_after_map J Prod.fst sourcePointKernel measurable_fst
    measurable_sourcePointKernel).symm

lemma rotated_forest_point_law (q : MarkedCode) (d : FiniteForestSeed) :
    triangleProbability.map (fun z => replaceForestPoint d (rotatePoint (rootTurn q d) z)) =
      forestPointKernel d := by
  have hr : MeasurePreserving (rotatePoint (rootTurn q d)) triangleProbability triangleProbability :=
    triangleCycle_probability_measurePreserving.iterate _
  have hm : Measurable (replaceForestPoint d) :=
    measurable_replaceForestPoint.comp (measurable_const.prodMk measurable_id)
  have he := Measure.map_map (μ := triangleProbability) hm hr.measurable
  rw [hr.map_eq] at he
  exact he.symm

lemma augmentJoint_snd (J : Measure JointCarrier) :
    (augmentJoint J).map Prod.snd=(J.map Prod.snd).bind forestPointKernel := by
  let := triangleProbability_probability
  rw [augmentJoint,Measure.map_map measurable_snd measurable_augmentPoints,
    product_map_as_bind _ _ _ (measurable_snd.comp measurable_augmentPoints)]
  calc
    J.bind (fun p => triangleProbability.map
        (fun z => (Prod.snd ∘ augmentPoints) (p,z))) =
        J.bind (fun p => forestPointKernel p.2) :=
      Measure.bind_congr_right (Filter.Eventually.of_forall
        (fun p => rotated_forest_point_law p.1 p.2))
    _ = (J.map Prod.snd).bind forestPointKernel :=
      (bind_after_map J Prod.snd forestPointKernel measurable_snd
        measurable_forestPointKernel).symm

/-- The full original finite ANY-SIDE recipe, including literal triangle
point matching, is now an OWN consequence of the precise published BASE
prior and the genuine independent-point refresh. Native N>0 includes N1;
the original total number of leaves is n=N+1 and theta0 is exactly zero. -/
theorem actual_finite_anyside_marked_recipe : PriorFiniteAnySideMarkedRecipe := by
  intro N hN
  obtain ⟨J,hJ,hfst,hsnd,hbase⟩ := Classical.published_finite_anyside_base N hN
  let := hJ
  refine ⟨augmentJoint J,augmentJoint_probability J,?_,?_,actual_augmentJoint_full_support J hbase⟩
  · rw [augmentJoint_fst,hfst,actual_markedCodeLaw_point_refresh]
  · rw [augmentJoint_snd,hsnd,actual_authorConditionedForestLaw_point_refresh]

/-- The SAME joint law with the already proved author-to-native forest
rebase. No WP/group/area-root limit is asserted by this native tree recipe. -/
theorem actual_native_finite_anyside_marked_recipe (N : ℕ) (hN : 0<N) :
    ∃ J : Measure JointCarrier, IsProbabilityMeasure J ∧
      J.map Prod.fst=markedCodeLaw 0 N ∧
      J.map Prod.snd=finiteConditionedForestLaw (N+1) ∧
      ∀ᵐ p ∂J, FiniteMarkedForestRepresents p.1 p.2 :=
  native_finite_anyside_recipe_of_author actual_finite_anyside_marked_recipe N hN

end WP.V5.Brownian.BC.AreaPointAugmentation
