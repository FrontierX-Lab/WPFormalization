import Papers.WP.Proof.Geometry.ActualCarrierNative.Lift
import Papers.WP.Proof.Geometry.HyperbolicSubgroupLoops

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierNative
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l

/-- The actual map from the COMPLETE inherited subgroup quotient to the
original surface. It is defined before any finite-area core assertion. -/
def ambientMap : C(OrbitSurface (inheritedLift B hc l s z hz).group, B.surface.Point) :=
  (⟨CoherentLift.sourceIsometry B.surface hc l,
    (CoherentLift.sourceIsometry B.surface hc l).continuous⟩ :
      C(OrbitSurface l.group, B.surface.Point)) |>.comp
    (SubgroupLoops.inclusion _ l.group (inheritedLift_group_le B hc l s z hz))

@[simp] theorem ambientMap_projection (x : ℍ) :
    ambientMap B hc l s z hz (OrbitSurface.projection (inheritedLift B hc l s z hz).group x) =
      B.surface.project x := rfl

theorem ambientMap_surjective : Function.Surjective (ambientMap B hc l s z hz) := by
  intro p
  obtain ⟨x, _, hx⟩ := B.surface.surjective_on_domain p
  exact ⟨OrbitSurface.projection (inheritedLift B hc l s z hz).group x, hx⟩

/-- All upstairs image sets refer to the same original projection, without
assuming that the quotient restriction is injective on a proposed core. -/
theorem ambientMap_projection_image (W : Set ℍ) :
    ambientMap B hc l s z hz ''
      (OrbitSurface.projection (inheritedLift B hc l s z hz).group '' W) =
        B.surface.project '' W := by
  rw [Set.image_image]
  rfl

end WP.V5.Stage1.CarrierNative
