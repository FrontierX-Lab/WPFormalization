import Papers.WP.Proof.Geometry.ActualFrontierSheetLength.GraphPortions
import Papers.WP.Proof.Geometry.ActualGraphHausdorffLength.Native
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Totals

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
open WP.V5.Stage1.PhysicalSides WP.V5.Stage1.SheetFlags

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

/-- The labelled physical frontier H1 sum has the ORIGINAL primitive
period budget, with exactly the two physical sides counted. -/
theorem actual_model_graph_boundary_sum_le_original_periods:
    (∑'c:C,(Measure.hausdorffMeasure 1:Measure (OrbitSurface (actualFaceGroup B hc l s z hz hNon c)))
      (Subtype.val '' graphBoundaryPart B hc l s z hz hNon c))≤
        2*ENNReal.ofReal (∑gamma∈s,B.curves.length gamma):=by
  calc
    _≤2*(Measure.hausdorffMeasure 1:Measure (Q).model.surface.Point) G:=
      actual_model_graph_boundary_sum_le_twice_graph B hc l s z hz hNon
    _≤_:=by
      gcongr
      exact GraphHausdorffLength.actual_native_graph_hausdorff_one_le_original_periods B hc l s z hz N
        (catalogueNetwork_support B hc l s) hNon

/-- Exact original edge durations, rather than an unrelated length model. -/
theorem actual_model_graph_boundary_sum_le_original_durations:
    (∑'c:C,(Measure.hausdorffMeasure 1:Measure (OrbitSurface (actualFaceGroup B hc l s z hz hNon c)))
      (Subtype.val '' graphBoundaryPart B hc l s z hz hNon c))≤
        2*ENNReal.ofReal (∑e:(N).Edge,((N).finish e-(N).start e)):=by
  rw [catalogueNetwork_total_length]
  exact actual_model_graph_boundary_sum_le_original_periods B hc l s z hz hNon

/-- In particular every actual graph-side boundary portion is H1 finite.
The physical cuff remainder is not included in this assertion. -/
theorem actual_model_graph_boundary_sum_lt_top:
    (∑'c:C,(Measure.hausdorffMeasure 1:Measure (OrbitSurface (actualFaceGroup B hc l s z hz hNon c)))
      (Subtype.val '' graphBoundaryPart B hc l s z hz hNon c))<⊤:=by
  apply lt_of_le_of_lt (actual_model_graph_boundary_sum_le_original_periods B hc l s z hz hNon)
  exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top

end WP.V5.Stage1.SheetLength
