import Papers.WP.Proof.Geometry.ActualCuspCoordinate.NativeArea
import Papers.WP.Proof.Geometry.ActualBoundarylessFrontier.Remainder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.Stage1.CuspCoordinate
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.CyclicMetric
open WP.V5.Stage1.SheetFlags WP.V5.Stage1.SheetLength WP.V5.Stage1.BoundarylessFrontier

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
local notation "N" => catalogueNetwork B hc l s
variable [hConn : PreconnectedSpace (catalogueNetwork B hc l s).support]
  (hNon : 2 ≤ s.card ∨ ∃ gamma ∈ s, ¬SimpleTrace B gamma)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
local notation "K" => FiniteCut.pieceGroup l.group
  (CorePI1.actualBoundaryCut B hc l s z hz N (catalogueNetwork_support B hc l s) hNon) z
local notation "C" => graphFaces B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
include hConn
attribute [local instance] sourceDiscrete sourceFree componentDiscrete componentFree

/-- SAME actual cusp face, counted original graph-boundary portion.
The non-graph cuff remainder is proved empty even if graph and cuff touch;
it is not discarded by a graph/cuff-disjointness hypothesis. -/
theorem actual_cusp_face_area_le_graph_boundary (c : C)
    (hC : IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon c)) :
    (Q).model.surface.area (graphFaceRegion B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon c) ≤
      (Measure.hausdorffMeasure 1 : Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
        (graphBoundaryPart B hc l s z hz hNon c) := by
  have hx : OrbitSurface.projection K (faceLiftBase B hc l s z hz hNon c) ∈
      actualFaceImage B hc l s z hz hNon c :=
    ⟨faceNativeBase B hc l s z hz hNon c, faceNativeBase_mem B hc l s z hz hNon c,
      (faceLiftBase_projection B hc l s z hz hNon c).symm⟩
  have hb := actual_cusp_face_area_le_model_frontier B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon c hC (faceLiftBase B hc l s z hz hNon c) hx
  have hf : (Measure.hausdorffMeasure 1 : Measure (OrbitSurface (actualFaceGroup B hc l s z hz hNon c)))
      (frontier (actualFaceModelRegion B hc l s z hz hNon c)) =
      (Measure.hausdorffMeasure 1 : Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c))) univ := by
    simpa only [image_univ,Subtype.range_coe] using
      (isometry_subtype_coe).hausdorffMeasure_image (Or.inl (by norm_num : (0 : ℝ) ≤ 1))
        (univ : Set (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
  have hd := actual_frontier_measure_eq_graph_add_cuff_remainder B hc l s z hz hNon c
  rw [actual_cusp_physicalCuffRemainder_hausdorff_one_zero B hc l s z hz hNon c hC,add_zero] at hd
  exact hb.trans_eq (hf.trans hd)

/-- Counted sum of ALL actual cusp-face areas, retaining the original face
and sheet multiplicities, is bounded by twice the ORIGINAL periods.
The boundary-cylinder and plane branches are separate OWN results. -/
theorem actual_cusp_face_area_sum_le_twice_original_periods :
    (∑' c : C, if IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon c) then
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N
        (catalogueNetwork_support B hc l s) hNon c) else 0) ≤
      2*ENNReal.ofReal (∑ gamma ∈ s, B.curves.length gamma) := by
  classical
  have hb : (∑' c : C, if IsCuspFillingCylinder (Q).model (graphFaceRegion B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon c) then
      (Q).model.surface.area (graphFaceRegion B hc l s z hz N
        (catalogueNetwork_support B hc l s) hNon c) else 0) ≤
      ∑' c : C, (Measure.hausdorffMeasure 1 : Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
        (graphBoundaryPart B hc l s z hz hNon c) := by
    apply ENNReal.tsum_le_tsum
    intro c
    split_ifs with hC
    · exact actual_cusp_face_area_le_graph_boundary B hc l s z hz hNon c hC
    · exact zero_le
  have ht := actual_model_graph_boundary_sum_le_original_periods B hc l s z hz hNon
  simp_rw [graphBoundaryPart_ambient_measure] at ht
  exact hb.trans ht

end WP.V5.Stage1.CuspCoordinate
