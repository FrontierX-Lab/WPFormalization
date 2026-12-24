import Papers.WP.Proof.Local.CarrierMinimality.ComponentFrontier
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives

/-! Carrying is expressed by the ACTUAL stabilizer of a lift of the
competitor's actual boundary-cut component. No intrinsic orientation lift
or unsupported individual-conjugacy-to-common-carrier step is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CarrierMinimality
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreCover WP.V5.Local.WordClusters WP.V5.Local.SupportCut
open WP.V5.Local.Complement WP.V5.Local.CutSimplicity
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (Z : IntrinsicPiece B) (RG : IntrinsicRegionData B Z) (BD : IntrinsicBoundaryData B Z)
include hc RG

theorem competitor_cut_preimage :
    projection (sourceGroup B.surface h) ⁻¹' downstairsCut (sourceGroup B.surface h) (boundaryAxes Z h) =
      B.surface.project ⁻¹' frontier (Z.point '' intrinsicInterior Z.model) := by
  rw [boundaryCut_eq_read_frontier Z hc h RG]
  ext z
  constructor
  · rintro ⟨p,hp,he⟩
    have he' : p = B.surface.project z :=
      (sourceRead B.surface hc h).injective (he.trans (sourceRead_project B.surface hc h z).symm)
    change B.surface.project z ∈ frontier (Z.point '' intrinsicInterior Z.model)
    rw [← he']
    exact hp
  · intro hz
    exact ⟨B.surface.project z,hz,sourceRead_project B.surface hc h z⟩

theorem competitor_component_subset_lift
    (c : Vertex (sourceGroup B.surface h) (boundaryAxes Z h))
    (hmeet : (componentRegion (sourceGroup B.surface h) (boundaryAxes Z h) c ∩
      B.surface.project ⁻¹' (Z.point '' intrinsicInterior Z.model)).Nonempty) :
    componentRegion (sourceGroup B.surface h) (boundaryAxes Z h) c ⊆
      B.surface.project ⁻¹' (Z.point '' intrinsicInterior Z.model) := by
  apply (WP.V5.Local.FilledComponent.componentRegion_preconnected _ _ c).subset_of_closure_inter_subset
    (Z.image_open.preimage (source_projection_continuous B.surface hc)) hmeet
  rintro z ⟨hzcl,hzR⟩
  by_contra hzU
  have hfront : z ∈ frontier (B.surface.project ⁻¹' (Z.point '' intrinsicInterior Z.model)) := by
    rw [frontier,(Z.image_open.preimage (source_projection_continuous B.surface hc)).interior_eq]
    exact ⟨hzcl,hzU⟩
  have hp := (source_projection_continuous B.surface hc).frontier_preimage_subset _ hfront
  have hzCut : z ∈ projection (sourceGroup B.surface h) ⁻¹'
      downstairsCut (sourceGroup B.surface h) (boundaryAxes Z h) := by
    rw [competitor_cut_preimage B hc h Z RG]
    exact hp
  exact hzR.1 hzCut

include BD

theorem competitor_component_frontier_project
    (c : Vertex (sourceGroup B.surface h) (boundaryAxes Z h)) :
    frontier (componentClosure (sourceGroup B.surface h) (boundaryAxes Z h) c) ⊆
      B.surface.project ⁻¹' frontier (Z.point '' intrinsicInterior Z.model) := by
  rw [← competitor_cut_preimage B hc h Z RG]
  exact componentClosure_frontier_subset_cut _ _ (boundaryAxes_isSimpleCut Z hc h BD) c

variable (W : Finset PSL2) (D : WordRootFamily (sourceGroup B.surface h) W)

/-- A carried real word is in the competitor's real open interior or is
exactly one of its true formal boundary classes. Self-paired sides are kept. -/
theorem carried_word_interior_or_boundary
    (c : Vertex (sourceGroup B.surface h) (boundaryAxes Z h))
    (hmeet : (componentRegion (sourceGroup B.surface h) (boundaryAxes Z h) c ∩
      B.surface.project ⁻¹' (Z.point '' intrinsicInterior Z.model)).Nonempty)
    (w : axialWords W) (hfix : axialWordDeck D w ∈ componentStabilizer (sourceGroup B.surface h) (boundaryAxes Z h) c) :
    (B.curves.trace (closedWordClass B.surface hc h B.curves W D w) ⊆ Z.point '' intrinsicInterior Z.model) ∨
      ∃ j : Fin Z.model.boundaries, closedWordClass B.surface hc h B.curves W D w = Z.primitiveProjection (Z.boundary.curve j) := by
  have hs := boundaryAxes_isSimpleCut Z hc h BD
  have hR := competitor_component_subset_lift B hc h Z RG c hmeet
  have hAx := stabilizer_axis_in_closure _ _ hs c (axialWordDeck D w) hfix (Finset.mem_filter.mp w.property).2
  have hSub : range (D w).root.axis ⊆ componentClosure (sourceGroup B.surface h) (boundaryAxes Z h) c := by
    rw [← (D w).axisSet_eq]
    exact hAx
  have hConv := (Complement.Classical.cut_component_geometry _ _ hs c).1
  rcases WP.Geometry.HyperbolicModel.FiniteCut.isometric_axis_interior_or_frontier _ isClosed_closure hConv
    (D w).root.axis (D w).root.isometry hSub with hInt | hFr
  · left
    rw [closedWordClass_trace B.surface hc h B.curves W D w]
    rintro p ⟨z,hz,rfl⟩
    rw [(D w).axisSet_eq] at hz
    exact hR ((Complement.Classical.cut_component_geometry _ _ hs c).2 ▸ hInt hz)
  · right
    have hTrace : B.curves.trace (closedWordClass B.surface hc h B.curves W D w) ⊆
        frontier (Z.point '' intrinsicInterior Z.model) := by
      rw [closedWordClass_trace B.surface hc h B.curves W D w]
      rintro p ⟨z,hz,rfl⟩
      rw [(D w).axisSet_eq] at hz
      exact competitor_component_frontier_project B hc h Z RG BD c (hFr hz)
    have hzAxis : (D w).root.axis 0 ∈ axisSet w.val := by rw [(D w).axisSet_eq]; exact mem_range_self 0
    have hzTrace : B.surface.project ((D w).root.axis 0) ∈ B.curves.trace (closedWordClass B.surface hc h B.curves W D w) := by
      rw [closedWordClass_trace B.surface hc h B.curves W D w]
      exact ⟨_,hzAxis,rfl⟩
    have hzBoundary := hTrace hzTrace
    rw [RG.frontier_image] at hzBoundary
    obtain ⟨j,hj⟩ := mem_iUnion.mp hzBoundary
    refine ⟨j,?_⟩
    by_contra hne
    have hAvoid := (disjoint_frontier_iff_isOpen.mpr Z.image_open).mono_left hTrace
    exact Set.disjoint_left.mp (boundary_disjoint_foreign B hc Z RG _ hAvoid j hne) hzTrace hj

end WP.V5.Local.CarrierMinimality
