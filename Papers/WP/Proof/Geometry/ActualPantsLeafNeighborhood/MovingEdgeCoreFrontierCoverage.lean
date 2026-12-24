import Papers.WP.Proof.Geometry.CarrierMonodromy.CompactRegionLift
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeLiftedFrontierCycles
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CoreOldLoopMatching
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.CorePrimitiveCircles
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalBoundaryLoopPromotion
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Whole

/-! Every convex-core wall of the actual compact neighborhood belongs to
the augmented cut defined by tightening its true essential frontier. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

universe u v
open Set Topology
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.LeafNeighborhood

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortRegularNeighborhoodGeometry WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.Critical.ShortConfiguration.ClosedLoop
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut FreeLoops
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.SourceLoops WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.CarrierMonodromy WP.V5.Stage1.SubsurfaceCandidate
open WP.V5.Stage1.CompactCoreBoundary WP.V5.Local.ConformalWitness.AnchoredHull
open WP.V5.Stage1.CorePI1

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
  (N : EmbeddedNetwork.{u,0} B.surface.Point) (D : NeighborhoodData N)
  (CY : WP.External.FiniteCyclicIntervalGeometry.Classics)
local instance movingCoreFrontierDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance movingCoreFrontierFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
local notation "E" => sourceIsometry B.surface hc l
local notation "P" => primitiveEquiv B.surface hc B.curves l
local notation "W" => essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l)

private theorem matched_primitive_wall_in_tightened_cut
    (H : Subgroup SL(2,ℝ)) [IsCancelSMul H ℍ] (hHK : H ≤ l.group)
    (a : PrimitiveAxis (DeckGroup H) univ) (j : D.rotation.BoundaryCycle N)
    (F : Finset (Classes.Primitive l.group)) (hW : ∀ b ∈ W, P b ∈ F)
    (hMatch : (ClosedLoop.postcompose (FreeLoops.primitiveLoop H a) (SubgroupLoops.inclusion H l.group hHK)).UnorientedFreelyHomotopic
      (mapLoop (E).symm (frontierCycle B N D CY j))) :
    range a.axis ⊆ upstairsCut l.group F := by
  let f := frontierCycle B N D CY j
  obtain ⟨b,haxis,_,hb⟩ := ambient_primitive_axis_of_native_old_boundary H l.group hHK a
    (mapLoop (E).symm f) ((mapLoop_simple_iff (E).symm f).mpr (frontierCycle_simple B N D CY j)) hMatch
  let c := Classes.classOf l.group b
  let d := (P).symm c
  let a' := axisToSL B.surface l (B.curves.representative d)
  have hc' : Classes.classOf l.group a' = c := (P).apply_symm_apply c
  have hEq : (FreeLoops.primitiveLoop l.group a').UnorientedFreelyHomotopic (FreeLoops.primitiveLoop l.group b) :=
    (FreeLoops.primitiveLoop_unorientedFreelyHomotopic_iff l.group _ _).mpr hc'
  have hF : (primitiveLoop B d).UnorientedFreelyHomotopic f := by
    rw [← source_primitiveLoop_eq B hc l d]
    simpa only [mapLoop_mapLoop_symm] using mapLoop_unoriented E (ClosedLoop.unoriented_trans hEq hb)
  have hPos : f.PositiveHomotopyLength := positiveHomotopyLength_of_unorientedFreelyHomotopic _ _
    (WP.Critical.ShortConfiguration.primitiveLoop_positiveHomotopyLength B hc (sourceLoopStraightening B hc l) d) hF
  let e : EssentialCycle B N D CY := ⟨j,hPos⟩
  have hd : d ∈ W := by
    apply Finset.mem_image.mpr
    refine ⟨e,Finset.mem_univ _,?_⟩
    exact ((sourceLoopStraightening B hc l).class_eq _ _).mp
      (ClosedLoop.unoriented_trans
        (straightenedLoop_class B hc (sourceLoopStraightening B hc l) (essentialFrontier B N D CY)
          (essentialFrontier_simple B N D CY) (essentialFrontier_positive B N D CY) e)
        (ClosedLoop.unoriented_symm hF))
  have hcF : c ∈ F := (P).apply_symm_apply c ▸ hW d hd
  have hTrace : Classes.trace l.group c = OrbitSurface.projection l.group '' range a.axis := by
    change Classes.trace l.group (Classes.classOf l.group b) = _
    rw [Classes.trace_classOf,haxis]
  intro x hx
  exact ⟨c,hcF,hTrace.symm ▸ mem_image_of_mem (OrbitSurface.projection l.group) hx⟩

variable (z : ℍ) (hz : B.surface.project z ∈ D.region)
local notation "H" => carrierSubgroup B.surface hc l D.region z hz
local notation "HK" => carrierSubgroup_le B.surface hc l D.region z hz
local instance movingCoreFrontierSubgroupDiscrete : DiscreteTopology H := SubgroupLoops.discrete_of_le H l.group HK
local instance movingCoreFrontierSubgroupFree : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H l.group HK

/-- The core cover uses the actual monodromy of the whole original compact
carrier. Comparing its boundary with the original frontier shows that
every point on the core frontier belongs to the literal tightened cut. -/
theorem actual_neighborhood_core_frontier_subset_tightened_cut
    [PathConnectedSpace D.region] [LocallyPathConnectedSpace D.region]
    (hFG : Subgroup.FG H) (hNon : ¬IsCyclic H)
    (C : Set ℍ) (hInv : Invariant H C) (hClosed : IsClosed C)
    (hConv : GeodesicallyConvex C) (hGeo : LocallyGeodesicBoundary C)
    (hArea : OrbitSurface.area H (imageDomain H C) ≠ ⊤)
    (hFrontier : IsCompact (frontier (imageDomain H C))) (hB : IsCompact (boundary H C))
    (o : ℍ) (ho : o ∈ interior C)
    (F : Finset (Classes.Primitive l.group)) (hW : ∀ b ∈ W, P b ∈ F) :
    frontier C ⊆ upstairsCut l.group F := by
  obtain ⟨V,e,hProj,_,hV,hReg,_,hFront,hPi⟩ :=
    carrier_lift_regular_compact_region B.surface hc l D.region z hz D.compact D.regular_closed
  obtain ⟨eV,heV⟩ := lifted_neighborhood_frontier_cycles N D CY V e hV.isClosed hFront
  let U := interior V
  have hReg' : interior (closure U) = U := by rw [show closure U = V from hReg]
  have hFrontEq : frontier U = frontier V := by
    rw [frontier,frontier,show closure U = V from hReg,hV.isClosed.closure_eq]
    rw [(show IsOpen U from isOpen_interior).interior_eq]
  let eU := eV.trans (Homeomorph.setCongr hFrontEq.symm)
  let : PathConnectedSpace V := e.surjective.pathConnectedSpace e.continuous
  let : PathConnectedSpace (closure U) := hReg.symm ▸ (inferInstance : PathConnectedSpace V)
  let x : closure U := ⟨(e ⟨B.surface.project z,hz⟩).val,hReg.symm ▸ (e ⟨B.surface.project z,hz⟩).property⟩
  have hPiEq (Y : Set (OrbitSurface H)) (he : Y = V) :
      Function.Surjective (FundamentalGroup.map
        (⟨Subtype.val,continuous_subtype_val⟩ : C(Y,OrbitSurface H))
        ⟨(e ⟨B.surface.project z,hz⟩).val,he.symm ▸ (e ⟨B.surface.project z,hz⟩).property⟩) := by
    subst Y
    exact hPi
  have hPi' : Function.Surjective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(closure U,OrbitSurface H)) x) := hPiEq _ hReg
  let eQ := actualCorePrimitiveCircleSystem H C hInv hClosed hGeo hB
  obtain ⟨m,hm⟩ := actual_core_boundary_loops_match_old_frontier H C hFG hNon hInv hClosed
    hConv hGeo hArea hFrontier hB o ho _ eQ U isOpen_interior hReg' (hReg.symm ▸ hV) x hPi' _ eU
  have hWall (i : Fin (boundaryClasses H C hInv hClosed hGeo hB).card) :
      range (Classes.representative H (actualCoreBoundaryClass H C hInv hClosed hGeo hB i)).axis
        ⊆ upstairsCut l.group F := by
    let I := SubgroupLoops.inclusion H l.group HK
    let j := (Fintype.equivFin (D.rotation.BoundaryCycle N)).symm (m i)
    let a := Classes.representative H (actualCoreBoundaryClass H C hInv hClosed hGeo hB i)
    have hLeft : ClosedLoop.postcompose (boundaryCircleLoop eQ i) (orbitInclusion H C) =
        FreeLoops.primitiveLoop H a :=
      actualCorePrimitiveCircleSystem_loop H C hInv hClosed hGeo hB i
    have hRight : ClosedLoop.postcompose (boundaryCircleLoop eU (m i)) I =
        mapLoop (E).symm (frontierCycle B N D CY j) := by
      apply ClosedLoop.ext_map
      ext t
      have he := heV (m i) t
      change I ((boundaryCircleLoop eV (m i)).map t) =
        (E).symm (frontierCycle B N D CY j |>.map t)
      rw [he]
      exact ContinuousMap.congr_fun hProj (D.boundaryHomeo ((cycleClosedLoop N D.rotation CY j).map t)).val
    have hMatch := hm i
    rw [hLeft] at hMatch
    apply matched_primitive_wall_in_tightened_cut B hc l N D CY H HK a j F hW
    rcases hMatch with h | h
    · exact Or.inl (hRight ▸ ClosedLoop.homotopy_postcompose h I)
    · exact Or.inr (hRight ▸ ClosedLoop.homotopy_postcompose h I)
  intro w hw
  have hq : OrbitSurface.projection H w ∈ frontier (imageDomain H C) := by
    rw [← CompactCoreBoundary.projected_frontier_eq H C hInv]
    exact mem_image_of_mem _ hw
  rw [← boundaryClasses_union H C hInv hClosed hGeo hB] at hq
  obtain ⟨b,hb,hq⟩ := mem_iUnion₂.mp hq
  let i := (boundaryClasses H C hInv hClosed hGeo hB).equivFin ⟨b,hb⟩
  have hi : actualCoreBoundaryClass H C hInv hClosed hGeo hB i = b :=
    congrArg Subtype.val ((boundaryClasses H C hInv hClosed hGeo hB).equivFin.symm_apply_apply ⟨b,hb⟩)
  obtain ⟨t,ht,hEq⟩ := hq
  have hcut := hWall i
  rw [hi] at hcut
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff H t w).mp hEq
  let d := Subgroup.inclusion HK g
  have hw' : d • t = w := hg
  rw [← hw']
  change OrbitSurface.projection l.group (d • t) ∈ cutTrace l.group F
  rw [OrbitSurface.projection_smul]
  exact hcut ht

end WP.V5.Stage1.LeafNeighborhood
