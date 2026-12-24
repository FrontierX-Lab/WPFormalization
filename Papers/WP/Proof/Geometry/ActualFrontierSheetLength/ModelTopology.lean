import Papers.WP.Proof.Geometry.ActualFrontierSheetLength.CountedSheets
import Papers.WP.Proof.Geometry.ActualFrontierSheetFlags.AllFaces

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


local instance sourceDiscrete:DiscreteTopology l.group:=CoherentLift.source_lift_discrete B.surface l
local instance sourceFree:IsCancelSMul l.group ℍ:=CoherentLift.source_lift_free B.surface l
local instance componentDiscrete (c:C):DiscreteTopology (actualFaceGroup B hc l s z hz hNon c):=
  SubgroupLoops.discrete_of_le _ K
    (componentGroup_le K (actualFaceImage B hc l s z hz hNon c) (faceLiftBase B hc l s z hz hNon c))
local instance componentFree (c:C):IsCancelSMul (actualFaceGroup B hc l s z hz hNon c) ℍ:=
  SubgroupLoops.free_of_le _ K
    (componentGroup_le K (actualFaceImage B hc l s z hz hNon c) (faceLiftBase B hc l s z hz hNon c))

/-- Countability of the ORIGINAL face index comes from actual relative
openness/local connectedness and the quotient map, not a finite-face input. -/
theorem actual_face_index_countable:Countable C:=by
  let _ :SecondCountableTopology (Q).model.surface.Point:=
    (actual_full_orbit_isometry B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).isEmbedding.secondCountableTopology
  let O:Set (Q).model.surface.Point:=Gᶜ
  have hO:IsOpen O:=(nativeGraph_compact B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).isClosed.isOpen_compl
  let _ :LocallyConnectedSpace (Q).model.surface.Point:=
    actual_native_locallyConnected B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
  let _ :LocallyConnectedSpace O:=hO.locallyConnectedSpace
  let _ :SecondCountableTopology (ConnectedComponents O):=
    (show IsOpenQuotientMap (ConnectedComponents.mk:O → ConnectedComponents O) from
      ⟨ConnectedComponents.surjective_coe,ConnectedComponents.continuous_coe,
        fun _ _=>isOpen_discrete _⟩).secondCountableTopology
  exact @countable_of_Lindelof_of_discrete (ConnectedComponents O) _ _ _

/-- The complete actual component quotient and its CLOSED frontier are
Polish with their true original topology/metric. -/
theorem actual_model_frontier_polish (c:C):
    PolishSpace (frontier (actualFaceModelRegion B hc l s z hz hNon c)):=by
  exact isClosed_frontier.polishSpace

/-- The physical graph portion in the frontier SUBTYPE. This is a literal
preimage, retaining the label c and every point of its actual quotient. -/
def graphBoundaryPart (c:C):Set (frontier (actualFaceModelRegion B hc l s z hz hNon c)):=
  {q|modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩∈G}

/-- Vertex exceptions are removed only temporarily for the sheet lemma. -/
def regularGraphBoundaryPart (c:C):Set (frontier (actualFaceModelRegion B hc l s z hz hNon c)):=
  {q|modelSheetNativePoint B hc l s z hz hNon ⟨c,q⟩∈G \ nativeVertices B hc l s z hz hNon}

theorem graphBoundaryPart_measurable (c:C):MeasurableSet (graphBoundaryPart B hc l s z hz hNon c):=
  (nativeGraph_compact B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).isClosed.measurableSet.preimage
    (model_face_frontier_native_continuous B hc l s z hz hNon c).measurable

theorem regularGraphBoundaryPart_measurable (c:C):MeasurableSet (regularGraphBoundaryPart B hc l s z hz hNon c):=by
  apply MeasurableSet.preimage _ (model_face_frontier_native_continuous B hc l s z hz hNon c).measurable
  exact (nativeGraph_compact B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).isClosed.measurableSet.diff
    (nativeVertices_finite B hc l s z hz hNon).isClosed.measurableSet

end WP.V5.Stage1.SheetLength
