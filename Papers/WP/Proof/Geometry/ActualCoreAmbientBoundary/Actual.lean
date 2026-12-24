import Papers.WP.Proof.Geometry.ActualCoreAmbientBoundary.Primitive
import Papers.WP.Proof.Geometry.ActualCarrierInterior.Actual
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Actual

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CoreAmbientBoundary
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "C" => CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)
local notation "Γ" => SL2Lift.group (CarrierNative.inheritedLift B hc l s z hz)
local instance : DiscreteTopology (CarrierHull.carrierPSLGroup B hc l s z hz) :=
  FGCore.actualPSL_discrete B hc l s z hz
local instance : IsCancelSMul (CarrierHull.carrierPSLGroup B hc l s z hz) ℍ :=
  FGCore.actualPSL_free B hc l s z hz

/-- The primitive projection for the actual original nonannular carrier,
with its genuine interior witness proved from that actual carrier. -/
def actualAmbientPrimitive (u : PrimitiveAxis (DeckGroup Γ) univ) : B.curves.Primitive :=
  ambientPrimitive B hc l s z hz z
    (CarrierInterior.actual_carrier_subset_core_interior B hc l s z hz N hN hNon
      (mem_pathComponentIn_self hz)) u

theorem actualAmbientPrimitive_length (u : PrimitiveAxis (DeckGroup Γ) univ) :
    B.curves.length (actualAmbientPrimitive B hc l s z hz N hN hNon u) = u.period :=
  ambientPrimitive_length B hc l s z hz z _ u

/-- Actual original simplicity of every native physical-boundary axis;
the normal local core geometry is supplied by the existing reviewed FG
result, not by an ambient simplicity or support-conclusion field. -/
theorem actualAmbientPrimitive_simple (u : PrimitiveAxis (DeckGroup Γ) univ)
    (hu : range u.axis ⊆ frontier C) :
    SimpleTrace B (actualAmbientPrimitive B hc l s z hz N hN hNon u) := by
  exact ambientPrimitive_simple B hc l s z hz z _
    (FGCore.Classical.finitelyGenerated_core_geometry
      (CarrierHull.carrierPSLGroup B hc l s z hz) (CarrierNative.inheritedLift B hc l s z hz)
      (CarrierHull.carrierPSLGroup_finitelyGenerated B hc l s z hz N hN)
      (CarrierHull.carrierPSLGroup_not_isCyclic B hc l s z hz N hN hNon)).2.1 u hu

theorem actualAmbientPrimitive_axis_map (u : PrimitiveAxis (DeckGroup Γ) univ) :
    ∃ phase : ℝ, ∃ reverse : Bool, ∀ t : ℝ,
      B.surface.project (u.axis t) = curveParam B
        (actualAmbientPrimitive B hc l s z hz N hN hNon u)
        (if reverse then phase - t else phase + t) :=
  ambientPrimitive_axis_map B hc l s z hz z _ u

end WP.V5.Stage1.CoreAmbientBoundary
