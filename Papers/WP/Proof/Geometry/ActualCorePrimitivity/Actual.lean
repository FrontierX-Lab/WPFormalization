import Papers.WP.Proof.Geometry.ActualCorePrimitivity.FullPromotion
import Papers.WP.Proof.Geometry.ActualCarrierInterior.Actual

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.BoundaryPrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)

/-- The whole actual native primitive catalogue, including formal boundary
axes, promotes to the original source. Nondegeneracy is derived from the
original nonannular finite network, rather than supplied as a new premise. -/
def actualPromoteNativeAxis
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ) :
    PrimitiveAxis (DeckGroup l.group) univ :=
  promoteNativeAxis B hc l s z hz z
    (CarrierInterior.actual_carrier_subset_core_interior B hc l s z hz N hN hNon
      (mem_pathComponentIn_self (by exact hz))) u

@[simp] theorem actualPromoteNativeAxis_axis
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ) :
    (actualPromoteNativeAxis B hc l s z hz N hN hNon u).axis = u.axis := rfl

@[simp] theorem actualPromoteNativeAxis_period
    (u : PrimitiveAxis (DeckGroup (CarrierNative.inheritedLift B hc l s z hz).group) univ) :
    (actualPromoteNativeAxis B hc l s z hz N hN hNon u).period = u.period := rfl

end WP.V5.Stage1.BoundaryPrimitive
