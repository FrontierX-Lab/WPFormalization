import Papers.WP.Proof.Geometry.ActualCorePI1.Coordinates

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
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "F" => actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The literal full-orbit map of the SAME actually constructed original
intrinsic piece, retaining its actual cut matrix subgroup. -/
def actualFullOrbitMap : C((Q).model.surface.Point, OrbitSurface K) :=
  sourceCutFullOrbitMap B hc l F (actualBoundaryCut_simple B hc l s z hz N hN hNon)
    (actualBoundaryCut_disjoint B hc l s z hz N hN hNon) z (actualBoundaryCut_point B hc l s z hz N hN hNon)

theorem actualFullOrbitMap_pi1_bijective (p : (Q).model.surface.Point) :
    Function.Bijective (FundamentalGroup.map (actualFullOrbitMap B hc l s z hz N hN hNon) p) :=
  sourceCutFullOrbitMap_pi1_bijective B hc l F (actualBoundaryCut_simple B hc l s z hz N hN hNon)
    (actualBoundaryCut_disjoint B hc l s z hz N hN hNon) z (actualBoundaryCut_point B hc l s z hz N hN hNon) p

theorem actualFullOrbitMap_project (x : ℍ) (hx : x ∈ (Q).model.surface.domain) :
    actualFullOrbitMap B hc l s z hz N hN hNon ((Q).model.surface.project x) =
      OrbitSurface.projection K x :=
  sourceCutFullOrbitMap_project B hc l F (actualBoundaryCut_simple B hc l s z hz N hN hNon)
    (actualBoundaryCut_disjoint B hc l s z hz N hN hNon) z (actualBoundaryCut_point B hc l s z hz N hN hNon) x hx

theorem actualPiecePoint_project (x : ℍ) (hx : x ∈ (Q).model.surface.domain) :
    (Q).point ((Q).model.surface.project x) = B.surface.project x :=
  sourceCutPoint_project B hc l F (actualBoundaryCut_simple B hc l s z hz N hN hNon)
    (actualBoundaryCut_disjoint B hc l s z hz N hN hNon) z (actualBoundaryCut_point B hc l s z hz N hN hNon) x hx

theorem actualPiecePoint_factorization (p : (Q).model.surface.Point) :
    (Q).point p = CoherentLift.sourceIsometry B.surface hc l
      (SubgroupLoops.inclusion K l.group (FiniteCut.pieceGroup_le l.group F z)
        (actualFullOrbitMap B hc l s z hz N hN hNon p)) := rfl

/-- The constructed actual carrier map has the exact original lifted
basepoint, proved using the actual interior injectivity and point triangle. -/
theorem actualCarrierPoint_base :
    actualCarrierPoint B hc l s z hz N hN hNon ⟨B.surface.project z, hN.symm ▸ hz⟩ =
      (Q).model.surface.project z := by
  have hzI : z ∈ interior (Q).model.surface.domain := by
    rw [CoreAmbientCut.actualCorePiece_domain]
    exact actualCorePoint_interior B hc l s z hz N hN hNon
  have hqI : (Q).model.surface.project z ∈ intrinsicInterior (Q).model := ⟨z, hzI, rfl⟩
  apply (Q).interior_injective
    (actualCarrierPoint_interior B hc l s z hz N hN hNon _) hqI
  exact (actualCarrierPoint_ambient B hc l s z hz N hN hNon _).trans
    (actualPiecePoint_project B hc l s z hz N hN hNon z (interior_subset hzI)).symm

/-- The actual graph-to-complete-subgroup map is the actual piece point
map followed by its proved SAME-group inclusion on the full orbit quotient. -/
def carrierFullMap : C(N.support, OrbitSurface K) :=
  (actualFullOrbitMap B hc l s z hz N hN hNon).comp (actualCarrierPoint B hc l s z hz N hN hNon)

theorem carrierFullMap_base :
    carrierFullMap B hc l s z hz N hN hNon ⟨B.surface.project z, hN.symm ▸ hz⟩ =
      OrbitSurface.projection K z := by
  change actualFullOrbitMap B hc l s z hz N hN hNon
    (actualCarrierPoint B hc l s z hz N hN hNon _) = _
  rw [actualCarrierPoint_base]
  apply actualFullOrbitMap_project
  rw [CoreAmbientCut.actualCorePiece_domain]
  exact interior_subset (actualCorePoint_interior B hc l s z hz N hN hNon)

/-- Exact original monodromy point-map factorization, on ALL graph
points, in the SAME actual matrices and original source. -/
theorem carrierFullMap_factorization :
    (SubgroupLoops.inclusion K l.group (FiniteCut.pieceGroup_le l.group F z)).comp
      (carrierFullMap B hc l s z hz N hN hNon) =
        CarrierMonodromy.carrierMap B.surface hc l N.support := by
  ext p
  apply (CoherentLift.sourceIsometry B.surface hc l).injective
  change CoherentLift.sourceIsometry B.surface hc l
    (SubgroupLoops.inclusion K l.group (FiniteCut.pieceGroup_le l.group F z)
      (actualFullOrbitMap B hc l s z hz N hN hNon (actualCarrierPoint B hc l s z hz N hN hNon p))) = _
  rw [← actualPiecePoint_factorization, actualCarrierPoint_ambient]
  exact ((CoherentLift.sourceIsometry B.surface hc l).apply_symm_apply p.val).symm

end WP.V5.Stage1.CorePI1
