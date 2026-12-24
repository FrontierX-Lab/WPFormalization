import Papers.WP.Proof.Geometry.ActualPlaneIsoperimetry.PlaneSet
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.BoundaryMetric
import Papers.WP.Proof.Geometry.QuotientHausdorff.Unfolding
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise
namespace WP.V5.Stage1.PlaneArea
open WP.Geometry.HyperbolicModel WP.V5.Stage1.CyclicFaces WP.V5.Stage1.CyclicMetric

/-- Contractibility kills the TRUE inclusion monodromy, hence the ACTUAL
component stabilizer, not an independently supplied group. -/
theorem componentGroup_eq_bot_of_contractible
    (Gamma:Subgroup SL(2,ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (U:Set (OrbitSurface Gamma)) [ContractibleSpace U] [LocallyPathConnectedSpace U]
    (x:ℍ) (hx:OrbitSurface.projection Gamma x∈U):
    componentGroup Gamma U x=⊥:=by
  have hm:subregionDeckGroup Gamma U x hx=⊥:=by
    ext g
    rw [Subgroup.mem_bot]
    constructor
    · intro hg
      obtain ⟨q,hq⟩:=hg
      have hq1:q=1:=Subsingleton.elim _ _
      have hg1:MulOpposite.op g=1:=hq.symm.trans (by rw [hq1,map_one])
      exact MulOpposite.op_injective hg1
    · rintro rfl
      exact Subgroup.one_mem _
  have hs:MulAction.stabilizer Gamma
      (connectedComponentIn (OrbitSurface.projection Gamma ⁻¹' U) x)=⊥:=
    (subregionDeckGroup_eq_connected_stabilizer Gamma U x hx).symm.trans hm
  change (MulAction.stabilizer Gamma
    (connectedComponentIn (OrbitSurface.projection Gamma ⁻¹' U) x)).map Gamma.subtype=⊥
  rw [hs,Subgroup.map_bot]

/-- Literal projection of a trivial actual subgroup is injective globally. -/
theorem projection_injective_of_group_bot
    (H:Subgroup SL(2,ℝ)) (hH:H=⊥):Function.Injective (OrbitSurface.projection H):=by
  intro p q hpq
  obtain ⟨g,hg⟩:=(OrbitSurface.projection_eq_iff H p q).mp hpq
  have hg1:(g:SL(2,ℝ))=1:=by simpa only [hH,Subgroup.mem_bot] using g.property
  change (g:SL(2,ℝ)) • p=q at hg
  simpa only [hg1,one_smul] using hg

/-- A complete trivial-subgroup quotient is an actual global homeomorphism;
this is derived from projection openness, not a model homeomorphism assumed
isometric. It transports full frontiers with their original multiplicity. -/
def trivialQuotientHomeomorph (H:Subgroup SL(2,ℝ)) [DiscreteTopology H]
    [IsCancelSMul H ℍ] (hH:H=⊥):ℍ≃ₜOrbitSurface H:=
  (Equiv.ofBijective (OrbitSurface.projection H)
    ⟨projection_injective_of_group_bot H hH,OrbitSurface.projection_surjective H⟩).toHomeomorphOfContinuousOpen
    (OrbitSurface.continuous_projection H) (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap

/-- Full area and full frontier H1 for the SAME trivial quotient image. -/
theorem trivial_quotient_area_frontier
    (H:Subgroup SL(2,ℝ)) [DiscreteTopology H] [IsCancelSMul H ℍ]
    (hH:H=⊥) (W:Set ℍ) (hW:MeasurableSet W):
    OrbitSurface.area H (OrbitSurface.projection H '' W)=(volume:Measure ℍ) W ∧
      (Measure.hausdorffMeasure 1:Measure (OrbitSurface H))
        (frontier (OrbitSurface.projection H '' W))=
      (Measure.hausdorffMeasure 1:Measure ℍ) (frontier W):=by
  refine ⟨OrbitSurface.area_image H hW (projection_injective_of_group_bot H hH).injOn,?_⟩
  have hfront:OrbitSurface.projection H '' frontier W=frontier (OrbitSurface.projection H '' W):=
    (trivialQuotientHomeomorph H hH).image_frontier W
  rw [←hfront]
  exact WP.V5.Stage1.QuotientH1.projection_hausdorff_one_image H (frontier W)
    isClosed_frontier.measurableSet (projection_injective_of_group_bot H hH).injOn

end WP.V5.Stage1.PlaneArea
