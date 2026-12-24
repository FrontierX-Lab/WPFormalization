import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftAtlasUnique.Chains
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftRealizationProposal.Root

/-! Normalized charts, actual algebraic fold group and original rooted state
of the SAME graft do not depend on its realization choice. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftAtlasUnique
open MeasureTheory Set Common VertexRoot RootForestEdges RootForestGeometry
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation GraftRealizationProposal

theorem actual_graft_charts_unique {g : GraftedData} (H : GraftMetricRegularity g)
    (D E : GraftDevelopingAtlas g) : D.chart=E.chart := by
  funext v
  obtain ⟨n,p,h0,hn,hf⟩ := exists_finite_raw_chain H
    (Sum.inl g.mark.1,triangleSide 0 0) (v,triangleSide 0 0)
  have he0 : D.chart (p 0).1=E.chart (p 0).1 := by
    rw [h0]
    exact D.root_chart.trans E.root_chart.symm
  have he := charts_equal_along_finite_chain D E n p hf he0 ⟨n,by omega⟩
  simpa only [hn] using he

theorem actual_graft_foldGenerator_unique {g : GraftedData} (H : GraftMetricRegularity g)
    (D E : GraftDevelopingAtlas g) (v : GraftVertex g) :
    graftFoldGenerator D v=graftFoldGenerator E v := by
  simp only [graftFoldGenerator,actual_graft_charts_unique H D E]

theorem actual_graft_holonomyGroup_unique {g : GraftedData} (H : GraftMetricRegularity g)
    (D E : GraftDevelopingAtlas g) : graftHolonomyGroup D=graftHolonomyGroup E := by
  simp only [graftHolonomyGroup,actual_graft_foldGenerator_unique H D E]

theorem actual_graft_group_unique {g : GraftedData} (R S : GraftDevelopingRealization g) :
    actualGraftGroup R.atlas R.holonomy=actualGraftGroup S.atlas S.holonomy := by
  apply Subtype.ext
  change SubgroupState.mk _ = SubgroupState.mk _
  apply congrArg SubgroupState.mk
  apply SetLike.coe_injective
  exact congrArg (fun G : Subgroup PSL2 => (G : Set PSL2))
    (actual_graft_holonomyGroup_unique R.regular.metric R.atlas S.atlas)

theorem actual_graft_rooted_state_unique {g : GraftedData} (R S : GraftDevelopingRealization g) :
    graftRootedHolonomyState R=graftRootedHolonomyState S := by
  unfold graftRootedHolonomyState
  rw [actual_graft_group_unique R S]

end WP.V5.Brownian.BC.GraftAtlasUnique
