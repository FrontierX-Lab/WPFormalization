import Papers.WP.Proof.Geometry.ActualCylinderAreaEstimate.ActualArea
import Papers.WP.Proof.Geometry.ActualFrontierSheetLength.PhysicalBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical
namespace WP.V5.Stage1.CylinderAreaEstimate
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel ConvexDomain
open WP.V5.Stage1.NativeFaces WP.V5.Stage1.NativeFaceMetric WP.V5.Stage1.StrongTrace
open WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.CyclicMetric
open WP.V5.Stage1.SheetFlags WP.V5.Stage1.SheetLength WP.V5.Stage1.CyclicFrontier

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
local notation "C" => graphFaces B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
include hConn
attribute [local instance] sourceDiscrete sourceFree componentDiscrete componentFree

/-- The literal model graph portion is exactly the original counted
frontier-subtype graphBoundaryPart, preserving all face/sheet multiplicity. -/
theorem actual_model_graph_portion_eq (c:C):
    frontier (actualFaceModelRegion B hc l s z hz hNon c)∩
      SubgroupLoops.inclusion (actualFaceGroup B hc l s z hz hNon c) K
        (componentGroup_le K (actualFaceImage B hc l s z hz hNon c)
          (faceLiftBase B hc l s z hz hNon c)) ⁻¹'
        (J '' nativeGraph B hc l s z hz N (catalogueNetwork_support B hc l s) hNon)=
      Subtype.val '' graphBoundaryPart B hc l s z hz hNon c:=by
  ext q
  constructor
  · rintro ⟨hq,⟨p,hp,hpJ⟩⟩
    let r:frontier (actualFaceModelRegion B hc l s z hz hNon c):=⟨q,hq⟩
    have he:modelSheetNativePoint B hc l s z hz hNon ⟨c,r⟩=p:=
      (actual_full_orbit_isometry B hc l s z hz N (catalogueNetwork_support B hc l s) hNon).injective
        ((modelSheetNativePoint_triangle B hc l s z hz hNon ⟨c,r⟩).trans hpJ.symm)
    refine ⟨r,?_,rfl⟩
    change modelSheetNativePoint B hc l s z hz hNon ⟨c,r⟩∈
      nativeGraph B hc l s z hz N (catalogueNetwork_support B hc l s) hNon
    exact he.symm ▸ hp
  · rintro ⟨r,hr,rfl⟩
    refine ⟨r.property,?_⟩
    exact ⟨modelSheetNativePoint B hc l s z hz hNon ⟨c,r⟩,hr,
      modelSheetNativePoint_triangle B hc l s z hz hNon ⟨c,r⟩⟩

/-- OWN final boundary-cylinder PER-FACE estimate, with the SAME original
Q/face/graphBoundaryPart/quotient metric and original physical periods.
All compact tests, actual cuff/period/waist, relative Green, area/H1
unfolding and finite WEIGHTED-area limits are supplied internally. -/
theorem actual_boundary_face_area_le_graph_boundary (c:C)
    (hC:IsBoundaryFillingCylinder (Q).model (Q).boundary
      (graphFaceRegion B hc l s z hz N (catalogueNetwork_support B hc l s) hNon c)):
    (Q).model.surface.area (graphFaceRegion B hc l s z hz N
      (catalogueNetwork_support B hc l s) hNon c)≤
      (Measure.hausdorffMeasure 1:Measure (frontier (actualFaceModelRegion B hc l s z hz hNon c)))
        (graphBoundaryPart B hc l s z hz hNon c):=by
  have hx:OrbitSurface.projection K (faceLiftBase B hc l s z hz hNon c)∈
      actualFaceImage B hc l s z hz hNon c:=
    ⟨faceNativeBase B hc l s z hz hNon c,faceNativeBase_mem B hc l s z hz hNon c,
      (faceLiftBase_projection B hc l s z hz hNon c).symm⟩
  have hb:=actual_boundary_face_area_le_model_graph B hc l s z hz N
    (catalogueNetwork_support B hc l s) hNon c hC (faceLiftBase B hc l s z hz hNon c) hx
  change _≤(Measure.hausdorffMeasure 1:Measure (OrbitSurface (actualFaceGroup B hc l s z hz hNon c)))
    (frontier (actualFaceModelRegion B hc l s z hz hNon c)∩
      SubgroupLoops.inclusion (actualFaceGroup B hc l s z hz hNon c) K
        (componentGroup_le K (actualFaceImage B hc l s z hz hNon c) (faceLiftBase B hc l s z hz hNon c)) ⁻¹'
        (J '' nativeGraph B hc l s z hz N (catalogueNetwork_support B hc l s) hNon)) at hb
  rw [actual_model_graph_portion_eq B hc l s z hz hNon c,
    graphBoundaryPart_ambient_measure B hc l s z hz hNon c] at hb
  exact hb

end WP.V5.Stage1.CylinderAreaEstimate
