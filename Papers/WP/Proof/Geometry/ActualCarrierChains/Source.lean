import Papers.WP.Proof.Geometry.ActualCarrierChains.Native
import Papers.WP.Proof.Geometry.ActualCarrierWall.Source

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierChains
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- Genuine complete lift lines in the LITERAL original source carrier
component, represented through its proved same-source primitive bijection. -/
def originalLineFamily : Set (Set ℍ) :=
  pathComponentLines l.group (PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l s) z

theorem originalLineFamily_union : (⋃ L ∈ originalLineFamily B hc l s z, L) =
    CarrierHull.liftedPathCarrier B s z := by
  change (⋃ L ∈ pathComponentLines l.group
    (PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l s) z, L) = _
  have he := pathComponentLines_union l.group
    (PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l s) z
  rw [CarrierWall.mapped_upstairs_eq_original] at he
  simpa only [iUnion_subtype, CarrierHull.liftedPathCarrier] using he

theorem originalLineFamily_are_lines (L : Set ℍ) (hL : L ∈ originalLineFamily B hc l s z) :
    ∃ a : ℝ → ℍ, Isometry a ∧ range a = L :=
  pathComponentLines_are_lines l.group _ z L hL

theorem originalLineFamily_intersection_connected (hz : B.surface.project z ∈ carrier B s) :
    ∀ L ∈ originalLineFamily B hc l s z, ∀ K ∈ originalLineFamily B hc l s z,
      Relation.ReflTransGen (fun L K => L ∈ originalLineFamily B hc l s z ∧
        K ∈ originalLineFamily B hc l s z ∧ (L ∩ K).Nonempty) L K := by
  have hz' : z ∈ FiniteCut.upstairsCut l.group
      (PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l s) := by
    rw [CarrierWall.mapped_upstairs_eq_original]
    exact hz
  exact pathComponentLines_intersection_connected l.group _ z hz'

end WP.V5.Stage1.CarrierChains
