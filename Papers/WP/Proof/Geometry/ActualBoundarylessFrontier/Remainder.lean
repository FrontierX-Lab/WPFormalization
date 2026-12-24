import Papers.WP.Proof.Geometry.ActualBoundarylessFrontier.ActualGraph
import Papers.WP.Proof.Geometry.ActualFrontierSheetLength.PhysicalBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.BoundarylessFrontier
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry WP.Critical.ShortConfiguration
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFrontier
open WP.V5.Stage1.PhysicalSides WP.V5.Stage1.SheetFlags WP.V5.Stage1.SheetLength

variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface)) (s:Finset B.curves.Primitive)
  (z:ℍ) (hz:B.surface.project z∈carrier B s)
local notation "N" => catalogueNetwork B hc l s
variable [hConn:PreconnectedSpace (catalogueNetwork B hc l s).support]
  (hNon:2 ≤ s.card ∨ ∃gamma∈s,¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "K" => FiniteCut.pieceGroup l.group
  (CorePI1.actualBoundaryCut B hc l s z hz N (catalogueNetwork_support B hc l s) hNon) z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "G" => nativeGraph B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "C" => graphFaces B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
include hConn


attribute [local instance] sourceDiscrete sourceFree componentDiscrete componentFree

/-- Exact existing-remainder adapter: the true subgroup inclusion and
native-point triangle identify the already-produced graph image. -/
theorem physicalCuffRemainder_empty_of_component_frontier_graph
    (c:C)
    (hgraph : frontier (actualFaceModelRegion B hc l s z hz hNon c) ⊆
      SubgroupLoops.inclusion (actualFaceGroup B hc l s z hz hNon c) K
        (componentGroup_le K (actualFaceImage B hc l s z hz hNon c)
          (faceLiftBase B hc l s z hz hNon c)) ⁻¹' (J '' G)) :
    physicalCuffRemainder B hc l s z hz hNon c = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  change modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩ ∉ G at hq
  obtain ⟨p,hp,hpi⟩ := hgraph q.property
  have he : modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩ = p :=
    (actual_full_orbit_isometry B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).injective
      ((modelSheetNativePoint_triangle B hc l s z hz hNon ⟨c,q⟩).trans hpi.symm)
  exact hq (he.symm ▸ hp)

/-- The ACTUAL non-graph cuff remainder is empty for a source cusp face.
Nothing asserts that the entire physical cuff is disjoint from the graph. -/
theorem actual_cusp_physicalCuffRemainder_empty
    (c:C) (hC:IsCuspFillingCylinder (Q).model
      (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c)) :
    physicalCuffRemainder B hc l s z hz hNon c = ∅ := by
  apply physicalCuffRemainder_empty_of_component_frontier_graph B hc l s z hz hNon c
  exact actual_cusp_component_frontier_graph B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon c hC (faceLiftBase B hc l s z hz hNon c)

theorem actual_plane_physicalCuffRemainder_empty
    (c:C) (he:Nonempty ((graphFaceRegion B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon c) ≃ₜ ℂ)) :
    physicalCuffRemainder B hc l s z hz hNon c = ∅ := by
  apply physicalCuffRemainder_empty_of_component_frontier_graph B hc l s z hz hNon c
  exact actual_plane_component_frontier_graph B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon c he (faceLiftBase B hc l s z hz hNon c)

theorem actual_cusp_physicalCuffRemainder_hausdorff_one_zero
    (c:C) (hC:IsCuspFillingCylinder (Q).model
      (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c)) :
    (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      (physicalCuffRemainder B hc l s z hz hNon c)=0 := by
  rw [actual_cusp_physicalCuffRemainder_empty B hc l s z hz hNon c hC,measure_empty]

theorem actual_plane_physicalCuffRemainder_hausdorff_one_zero
    (c:C) (he:Nonempty ((graphFaceRegion B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon c) ≃ₜ ℂ)) :
    (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      (physicalCuffRemainder B hc l s z hz hNon c)=0 := by
  rw [actual_plane_physicalCuffRemainder_empty B hc l s z hz hNon c he,measure_empty]

end WP.V5.Stage1.BoundarylessFrontier
