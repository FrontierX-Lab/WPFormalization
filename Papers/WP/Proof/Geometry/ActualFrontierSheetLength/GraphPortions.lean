import Papers.WP.Proof.Geometry.ActualFrontierSheetLength.ModelTopology

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SheetLength
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFrontier
open WP.V5.Stage1.PhysicalSides WP.V5.Stage1.SheetFlags WP.V5.Stage1.CyclicMetric WP.V5.Stage1.CyclicFrontier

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

/-- Removing actual vertex preimages changes NO sheet H1 mass. Neither
finite valence nor a finite fibre bound at vertices is used. -/
theorem graphBoundaryPart_measure_eq_regular (c:C):
    (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      (graphBoundaryPart B hc l s z hz hNon c)=
    (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      (regularGraphBoundaryPart B hc l s z hz hNon c):=by
  symm
  change (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
    ((graphBoundaryPart B hc l s z hz hNon c) \
      {q|modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩∈nativeVertices B hc l s z hz hNon})=_
  exact measure_sdiff_null (actual_model_vertex_sheet_hausdorff_one_zero B hc l s z hz hNon c)

/-- The actual model-frontier sum over the ORIGINAL native graph is
bounded by TWO times graph H1, keeping all original component labels and
quotient points. Vertices are already restored in this final statement. -/
theorem actual_graph_boundary_sum_le_twice_graph:
    (∑' c:C,(Measure.hausdorffMeasure 1:Measure
      (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      (graphBoundaryPart B hc l s z hz hNon c))≤
        2*(Measure.hausdorffMeasure 1:Measure (Q).model.surface.Point) G:=by
  let _ :Countable C:=actual_face_index_countable B hc l s z hz hNon
  let _ (c:C):PolishSpace (frontier (actualFaceModelRegion B hc l s z hz hNon c)):=
    actual_model_frontier_polish B hc l s z hz hNon c
  let f (c:C) (q:frontier (actualFaceModelRegion B hc l s z hz hNon c)):=
    modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩
  let T:Set (Q).model.surface.Point:=G \ nativeVertices B hc l s z hz hNon
  have hT:MeasurableSet T:=
    (nativeGraph_compact B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).isClosed.measurableSet.diff
      (nativeVertices_finite B hc l s z hz hNon).isClosed.measurableSet
  have hlocal:∀c q,∃U:Set (frontier (actualFaceModelRegion B hc l s z hz hNon c)),
      IsOpen U ∧ q∈U ∧ Isometry (fun y:U=>f c y.val):=by
    intro c q
    obtain ⟨r,hr,hi⟩:=model_face_frontier_native_local_isometry B hc l s z hz hNon c q
    exact ⟨Metric.ball q r,Metric.isOpen_ball,Metric.mem_ball_self hr,hi⟩
  have htwo:∀a b c:ActualModelSheets B hc l s z hz hNon,
      f a.1 a.2∈T → f a.1 a.2=f b.1 b.2 → f a.1 a.2=f c.1 c.2 → a=b ∨ a=c ∨ b=c:=by
    intro a b c ha hab hac
    apply actual_all_face_graph_fibre_at_most_two B hc l s z hz hNon a b c hab hac ha.1
    intro hav
    exact ha.2 ⟨ha.1,hav⟩
  calc
    _=∑'c:C,(Measure.hausdorffMeasure 1:Measure
      (frontier (actualFaceModelRegion B hc l s z hz hNon c))) (f c ⁻¹' T):=by
        exact tsum_congr (graphBoundaryPart_measure_eq_regular B hc l s z hz hNon)
    _≤2*(Measure.hausdorffMeasure 1:Measure (Q).model.surface.Point) T:=
      tsum_hausdorff_one_preimage_le_twice f
        (model_face_frontier_native_continuous B hc l s z hz hNon) hlocal T hT htwo
    _=2*(Measure.hausdorffMeasure 1:Measure (Q).model.surface.Point) G:=by
      rw [measure_sdiff_null (nativeVertices_hausdorff_one_zero B hc l s z hz hNon)]

/-- Each physical model portion is measured in its ORIGINAL complete
quotient metric. Subtype H1 and ambient H1 agree by the true isometric
inclusion, with no alteration of periods or point multiplicities. -/
theorem graphBoundaryPart_ambient_measure (c:C):
    (Measure.hausdorffMeasure 1:Measure (OrbitSurface (actualFaceGroup B hc l s z hz hNon c)))
      (Subtype.val '' graphBoundaryPart B hc l s z hz hNon c)=
    (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      (graphBoundaryPart B hc l s z hz hNon c):=
  (isometry_subtype_coe).hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ)≤1)) _

/-- Quantitative graph-side bound in the complete physical quotient
metrics; coincident images from distinct faces are still summed. -/
theorem actual_model_graph_boundary_sum_le_twice_graph:
    (∑'c:C,(Measure.hausdorffMeasure 1:Measure (OrbitSurface (actualFaceGroup B hc l s z hz hNon c)))
      (Subtype.val '' graphBoundaryPart B hc l s z hz hNon c))≤
      2*(Measure.hausdorffMeasure 1:Measure (Q).model.surface.Point) G:=by
  simp_rw [graphBoundaryPart_ambient_measure]
  exact actual_graph_boundary_sum_le_twice_graph B hc l s z hz hNon

end WP.V5.Stage1.SheetLength
