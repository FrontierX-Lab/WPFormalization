import Papers.WP.Proof.Geometry.ActualCoreLoopPrimitive.SourceCut
import Papers.WP.Proof.Geometry.ActualCorePI1.ActualOrbit

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreLoopPrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local instance coreLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance coreLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The SAME original point map is continuous on the full actual core,
including its physical boundary, by its proved literal orbit factorization. -/
def coreAmbientMap : C((Q).model.surface.Point, B.surface.Point) where
  toFun := (Q).point
  continuous_toFun :=
    ((CoherentLift.sourceIsometry B.surface hc l).continuous.comp
      ((SubgroupLoops.inclusion K l.group (FiniteCut.pieceGroup_le l.group F z)).continuous.comp
        (CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon).continuous)).congr
      fun p => (CorePI1.actualPiecePoint_factorization B hc l s z hz N hN hNon p).symm

/-- A loop IN the SAME actual core representing one original primitive
produces its genuine native class in that core's actual catalogue.
No desired native representative or root-closure field is assumed. -/
theorem exists_actualCore_class_of_loop (f : ClosedLoop (Q).model.surface.Point)
    (δ : B.curves.Primitive)
    (hhom : (ClosedLoop.postcompose f (coreAmbientMap B hc l s z hz N hN hNon)).UnorientedFreelyHomotopic (primitiveLoop B δ)) :
    ∃ c : Classes.Primitive K, (Q).primitiveProjection (ULift.up c) = δ := by
  let fK := ClosedLoop.postcompose f (CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon)
  have he : SourceLoops.mapLoop (CoherentLift.sourceIsometry B.surface hc l)
      (ClosedLoop.postcompose fK (SubgroupLoops.inclusion K l.group (FiniteCut.pieceGroup_le l.group F z))) =
        ClosedLoop.postcompose f (coreAmbientMap B hc l s z hz N hN hNon) := by
    apply ClosedLoop.ext_map
    ext t
    exact (CorePI1.actualPiecePoint_factorization B hc l s z hz N hN hNon (f.map t)).symm
  have hh := he.symm ▸ hhom
  obtain ⟨c, hproj, _⟩ := exists_sourceCut_class_of_loop B hc l F z
    (CorePI1.actualBoundaryCut_point B hc l s z hz N hN hNon)
    (CorePI1.actualBoundaryCut_simple B hc l s z hz N hN hNon)
    (CorePI1.actualBoundaryCut_disjoint B hc l s z hz N hN hNon) fK δ hh
  exact ⟨c, hproj⟩

end WP.V5.Stage1.CoreLoopPrimitive
