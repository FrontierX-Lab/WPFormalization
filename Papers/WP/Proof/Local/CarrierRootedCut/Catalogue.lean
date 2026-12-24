import Papers.WP.Proof.Local.CarrierRootedCut.Trace
import Papers.WP.Proof.Local.CarrierCut.Catalogue
import Papers.WP.Proof.Local.CutSimplicity.BoundaryPairs

/-! Deduplicated physical boundary images depend ONLY on the SAME actual
carrier image. Formal sides themselves are not deduplicated. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.CarrierRootedCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CutSimplicity WP.V5.CarrierCut

/-- True equality of actual finite primitive catalogues, not only their
cardinalities, total lengths, traces as sets or numeric cut types. -/
theorem boundaryCatalogue_image_eq (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
    (l:SL2Lift (sourceDeck B.surface)) (Q R:IntrinsicPiece B)
    (QD:IntrinsicRegionData B Q) (RD:IntrinsicRegionData B R)
    (QB:IntrinsicBoundaryData B Q) (RB:IntrinsicBoundaryData B R)
    (hY:Q.point '' intrinsicInterior Q.model=R.point '' intrinsicInterior R.model) :
    boundaryCatalogue B Q=boundaryCatalogue B R := by
  apply Finset.Subset.antisymm
  · intro gamma hg
    obtain ⟨j,_hj,rfl⟩:=Finset.mem_image.mp hg
    apply source_primitive_mem_cut B hc l (boundaryCatalogue B R)
      (boundaryCatalogue_simple B R) (fun a ha b hb hab=>boundaryCatalogue_disjoint B R RB a b ha hb hab)
    have hs:=boundary_trace_subset_frontier B Q QD j
    rw [hY,RD.frontier_image] at hs
    intro p hp
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hs hp)
    exact mem_iUnion₂.mpr ⟨R.primitiveProjection (R.boundary.curve i),
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi⟩
  · intro gamma hg
    obtain ⟨j,_hj,rfl⟩:=Finset.mem_image.mp hg
    apply source_primitive_mem_cut B hc l (boundaryCatalogue B Q)
      (boundaryCatalogue_simple B Q) (fun a ha b hb hab=>boundaryCatalogue_disjoint B Q QB a b ha hb hab)
    have hs:=boundary_trace_subset_frontier B R RD j
    rw [←hY,QD.frontier_image] at hs
    intro p hp
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hs hp)
    exact mem_iUnion₂.mpr ⟨Q.primitiveProjection (Q.boundary.curve i),
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,hi⟩
end WP.V5.CarrierRootedCut
