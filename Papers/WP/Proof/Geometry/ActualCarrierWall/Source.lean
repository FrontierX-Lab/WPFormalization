import Papers.WP.Proof.Geometry.ActualCarrierWall.Component
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.FiniteCut
import Papers.WP.Proof.Geometry.ActualCarrierCore.Equality

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierWall
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge FiniteCut ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- The native finite primitive lift family is the literal ORIGINAL
carrier preimage, for arbitrary primitive curves, including nonsimple ones. -/
theorem mapped_upstairs_eq_original :
    upstairsCut l.group (PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l s) =
      B.surface.project ⁻¹' carrier B s := by
  ext x
  constructor
  · intro hx
    obtain ⟨c, hcF, hxC⟩ := hx
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hcF
    have hp : CoherentLift.sourceIsometry B.surface hc l (OrbitSurface.projection l.group x) ∈
        CoherentLift.sourceIsometry B.surface hc l ''
          Classes.trace l.group (CoherentLift.primitiveEquiv B.surface hc B.curves l γ) :=
      ⟨_, hxC, rfl⟩
    rw [CoherentLift.primitiveEquiv_trace] at hp
    exact mem_iUnion₂.mpr ⟨γ, hγ, hp⟩
  · intro hx
    obtain ⟨γ, hγ, hxγ⟩ := mem_iUnion₂.mp hx
    refine ⟨CoherentLift.primitiveEquiv B.surface hc B.curves l γ,
      Finset.mem_map.mpr ⟨γ, hγ, rfl⟩, ?_⟩
    rw [← CoherentLift.primitiveEquiv_trace B.surface hc B.curves l γ] at hxγ
    obtain ⟨q, hq, he⟩ := hxγ
    have he' : q = OrbitSurface.projection l.group x :=
      (CoherentLift.sourceIsometry B.surface hc l).injective he
    exact he' ▸ hq

include hc l in
/-- The original arbitrary-universe carrier path component meeting a
convex boundary wall must be that whole wall. All native lift incidence is
identified with the SAME original projection before invoking propagation. -/
theorem original_pathComponent_eq_wall (z : ℍ) (C : Set ℍ)
    (hC : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
    (hPC : CarrierHull.liftedPathCarrier B s z ⊆ C)
    (hMeet : (CarrierHull.liftedPathCarrier B s z ∩ i.val).Nonempty) :
    CarrierHull.liftedPathCarrier B s z = i.val := by
  change pathComponentIn (B.surface.project ⁻¹' carrier B s) z = i.val
  have he := mapped_upstairs_eq_original B hc l s
  have hPC' : pathComponentIn
      (upstairsCut l.group (PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l s)) z ⊆ C := by
    rw [he]
    exact hPC
  have hm : (pathComponentIn
      (upstairsCut l.group (PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l s)) z ∩ i.val).Nonempty := by
    rw [he]
    exact hMeet
  rw [← he]
  exact pathComponent_eq_wall l.group _ z C hC o ho i hPC' hm

end WP.V5.Stage1.CarrierWall
