import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.GraftGraph
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.AuthorPush

/-! Joint realization of the original root and all attached children. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase

open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry
open MeasureTheory Set Function

open RootCone SourceConstruction

theorem prior_of_trajectory (S0 : ClassicalSpineSource rootType)
    (S : ClassicalSpineSource FixedCutProduct.halfType)
    (h : (sourceSeedLaw S).map seedTrajectory = sourceTrajectoryLaw rootType S0) :
    PriorAuthorRootFactorization S0 S := by
  let _ : IsProbabilityMeasure (sourceSeedLaw S) := sourceSeedLaw_probability S
  let _ : IsProbabilityMeasure S0.probability := S0.isProbability
  let _ : Nonempty (Spine 0) := nonempty_of_isProbabilityMeasure S0.probability
  have he : MeasurableEmbedding (Subtype.val : Spine 0 → Trajectory) :=
    MeasurableEmbedding.subtype_coe (measurableSet_validTrajectory 0)
  let path (z : sourceSeed) : Spine 0 := he.invFun (seedTrajectory z)
  let draw (z : sourceSeed) := (path z,sourceGraft z)
  have hm : Measurable path := he.measurable_invFun.comp measurable_seedTrajectory
  have hd : Measurable draw := hm.prodMk measurable_sourceGraft
  have hp (z : sourceSeed) (hz : goodInput z) : (path z).val = seedTrajectory z := by
    have hv : ValidTrajectory 0 (seedTrajectory z) :=
      valid_assemble _ _ _ _ _ hz.1 hz.2
    exact congrArg Subtype.val (he.leftInverse_invFun (⟨seedTrajectory z,hv⟩ : Spine 0))
  refine ⟨authorRootRaw_pos,authorRootRaw_lt_top,measurable_attach S,
    (sourceSeedLaw S).map draw,?_,?_,?_,?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff hd.aemeasurable).mpr inferInstance
  · rw [Measure.map_map measurable_fst hd]
    apply he.map_injective
    rw [Measure.map_map he.measurable (measurable_fst.comp hd)]
    exact (Measure.map_congr ((sourceSeedLaw_good S).mono hp)).trans h
  · rw [Measure.map_map measurable_snd hd]
    exact sourceSeedLaw_sourceGraft S
  · have hg : ∀ᵐ q ∂(sourceSeedLaw S).map draw, onGraph q := by
      apply (ae_map_iff hd.aemeasurable measurableSet_onGraph).mpr
      filter_upwards [sourceSeedLaw_good S] with z hz
      exact ⟨rfl,recover_good z hz,(hp z hz).trans (recover_trajectory z).symm⟩
    exact hg.mono onGraph_represents

end WP.V5.Brownian.BC.P0AuthorRebase
