import Papers.WP.Proof.Geometry.ActualCorePI1.SourceInterior
import Papers.WP.Proof.Geometry.ActualCoreAmbientCut.Actual

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CorePI1
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)

/-- The interior of the ACTUAL original core piece is homeomorphic to its
literal original point-map image, using the actual finite-cut component
homeomorphism and SAME-source ULift transport. -/
def corePieceInteriorHomeomorph (o : ℍ) (ho : o ∈ interior C)
    (hgeo : LocallyGeodesicBoundary C) (hB : IsCompact (boundary Γ C)) :
    intrinsicInterior (CoreAmbientCut.sourceCorePiece B hc l s z hz o ho hgeo hB).model ≃ₜ
      (CoreAmbientCut.sourceCorePiece B hc l s z hz o ho hgeo hB).point ''
        intrinsicInterior (CoreAmbientCut.sourceCorePiece B hc l s z hz o ho hgeo hB).model :=
  sourceCutInteriorPointHomeomorph B hc l (CoreAmbientCut.ambientBoundaryCut B hc l s z hz o ho hgeo hB)
    (CoreAmbientCut.ambientBoundaryCut_simple B hc l s z hz o ho hgeo hB)
    (CoreAmbientCut.ambientBoundaryCut_disjoint B hc l s z hz o ho hgeo hB) o
    (CoreAmbientCut.interior_subset_cutOpen B hc l s z hz o ho hgeo hB ho)

variable (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon

def actualCoreInteriorHomeomorph :
    intrinsicInterior (Q).model ≃ₜ (Q).point '' intrinsicInterior (Q).model :=
  corePieceInteriorHomeomorph B hc l s z hz z _ _ _

theorem actualCoreInteriorHomeomorph_apply (p : intrinsicInterior (Q).model) :
    (actualCoreInteriorHomeomorph B hc l s z hz N hN hNon p).val = (Q).point p.val := rfl

theorem actual_network_subset_pointImage : N.support ⊆ (Q).point '' intrinsicInterior (Q).model := by
  intro p hp
  rw [hN] at hp
  obtain ⟨c, hcS, hpC⟩ := mem_iUnion₂.mp hp
  exact CoreAmbientCut.actualCorePiece_contains B hc l s z hz N hN hNon c hcS hpC

/-- The actual carrier's continuous point map into its SAME original
intrinsic completion is CONSTRUCTED using the proved interior inverse. -/
def actualCarrierPoint : C(N.support, (Q).model.surface.Point) where
  toFun p := ((actualCoreInteriorHomeomorph B hc l s z hz N hN hNon).symm
    ⟨p.val, actual_network_subset_pointImage B hc l s z hz N hN hNon p.property⟩).val
  continuous_toFun := continuous_subtype_val.comp
    ((actualCoreInteriorHomeomorph B hc l s z hz N hN hNon).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

theorem actualCarrierPoint_ambient (p : N.support) :
    (Q).point (actualCarrierPoint B hc l s z hz N hN hNon p) = p.val := by
  let H := actualCoreInteriorHomeomorph B hc l s z hz N hN hNon
  let q : (Q).point '' intrinsicInterior (Q).model :=
    ⟨p.val, actual_network_subset_pointImage B hc l s z hz N hN hNon p.property⟩
  have h := actualCoreInteriorHomeomorph_apply B hc l s z hz N hN hNon (H.symm q)
  exact h.symm.trans (congrArg Subtype.val (H.apply_symm_apply q))

theorem actualCarrierPoint_interior (p : N.support) :
    actualCarrierPoint B hc l s z hz N hN hNon p ∈ intrinsicInterior (Q).model :=
  ((actualCoreInteriorHomeomorph B hc l s z hz N hN hNon).symm
    ⟨p.val, actual_network_subset_pointImage B hc l s z hz N hN hNon p.property⟩).property

end WP.V5.Stage1.CorePI1
