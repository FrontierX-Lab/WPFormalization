import Papers.WP.Proof.Geometry.ActualFrontierSheetLength.PeriodBudget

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

/-- Every remaining boundary point maps to a REAL physical cuff. This
uses the true frontier alternative and does not posit graph/cuff disjointness. -/
theorem model_frontier_graph_or_physical_cuff
    (c:C) (q:frontier (actualFaceModelRegion B hc l s z hz hNon c)):
    modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩∈G ∨
      modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩∈intrinsicBoundary (Q).model:=by
  let d:ActualModelSheets B hc l s z hz hNon:=⟨c,q⟩
  have h:=actual_frontier_representative_native B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
    c (faceLiftBase B hc l s z hz hNon c) (modelSheetRepresentative B hc l s z hz hNon d) ?_
  · exact h.2
  · change OrbitSurface.projection (actualFaceGroup B hc l s z hz hNon c)
      (modelSheetRepresentative B hc l s z hz hNon d)∈frontier (actualFaceModelRegion B hc l s z hz hNon c)
    have he:OrbitSurface.projection (actualFaceGroup B hc l s z hz hNon c)
        (modelSheetRepresentative B hc l s z hz hNon d)=q.val:=
      modelSheetRepresentative_spec B hc l s z hz hNon d
    exact he.symm ▸ q.property

/-- The SEPARATE physical remainder is defined by removing only the
already-counted graph portion. Graph/cuff intersections stay in the graph
term, so they are not counted a second time by an unjustified disjointness. -/
def physicalCuffRemainder (c:C):Set (frontier (actualFaceModelRegion B hc l s z hz hNon c)):=
  (graphBoundaryPart B hc l s z hz hNon c)ᶜ

theorem physicalCuffRemainder_subset_actual_cuff (c:C):
    physicalCuffRemainder B hc l s z hz hNon c⊆
      {q|modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩∈intrinsicBoundary (Q).model}:=by
  intro q hq
  exact (model_frontier_graph_or_physical_cuff B hc l s z hz hNon c q).resolve_left hq

theorem physicalCuffRemainder_measurable (c:C):
    MeasurableSet (physicalCuffRemainder B hc l s z hz hNon c):=
  (graphBoundaryPart_measurable B hc l s z hz hNon c).compl

/-- EXACT boundary decomposition in each actual model. The cuff term is
left explicit; this packet makes no Green/cuff flux assertion. -/
theorem actual_frontier_measure_eq_graph_add_cuff_remainder (c:C):
    (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c))) univ=
    (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      (graphBoundaryPart B hc l s z hz hNon c)+
    (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      (physicalCuffRemainder B hc l s z hz hNon c):=by
  symm
  exact measure_add_measure_compl (graphBoundaryPart_measurable B hc l s z hz hNon c)

/-- Counted whole boundary = counted graph boundary + the SEPARATE actual
physical remainder. Every face and quotient-sheet multiplicity is retained. -/
theorem actual_frontier_sum_eq_graph_add_cuff_remainder:
    (∑'c:C,(Measure.hausdorffMeasure 1:Measure
      (frontier (actualFaceModelRegion B hc l s z hz hNon c))) univ)=
    (∑'c:C,(Measure.hausdorffMeasure 1:Measure
      (frontier (actualFaceModelRegion B hc l s z hz hNon c))) (graphBoundaryPart B hc l s z hz hNon c))+
    (∑'c:C,(Measure.hausdorffMeasure 1:Measure
      (frontier (actualFaceModelRegion B hc l s z hz hNon c))) (physicalCuffRemainder B hc l s z hz hNon c)):=by
  simp_rw [actual_frontier_measure_eq_graph_add_cuff_remainder]
  exact ENNReal.tsum_add

/-- The portion lying OUTSIDE the actual physical cuff is covered by the
quantitative graph term; no graph/cuff disjointness premise is inserted. -/
theorem actual_non_cuff_frontier_sum_le_original_periods:
    (∑'c:C,(Measure.hausdorffMeasure 1:Measure
      (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
      {q|modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩∉intrinsicBoundary (Q).model})≤
    2*ENNReal.ofReal (∑gamma∈s,B.curves.length gamma):=by
  have hsub (c:C):
      {q|modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩∉intrinsicBoundary (Q).model}⊆
        graphBoundaryPart B hc l s z hz hNon c:=by
    intro q hq
    exact (model_frontier_graph_or_physical_cuff B hc l s z hz hNon c q).resolve_right hq
  apply le_trans (ENNReal.tsum_le_tsum (fun c=>measure_mono (hsub c)))
  have h:=actual_model_graph_boundary_sum_le_original_periods B hc l s z hz hNon
  simpa only [graphBoundaryPart_ambient_measure] using h

end WP.V5.Stage1.SheetLength
