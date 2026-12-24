import Papers.WP.Proof.Geometry.ActualCoreEmbedding.Fibers
import Papers.WP.Proof.Geometry.ActualCarrierNative.Core
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.Actual

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoreEmbedding
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)
  (hz : B.surface.project z ∈ carrier B s)

/-- The actual COMPLETE subgroup quotient map is injective on its actual
core interior. Its metric/Borel carrier is unchanged; no finite-area model
or ambient embedding is supplied as a hypothesis. -/
theorem ambientMap_injOn_coreInterior : Set.InjOn (CarrierNative.ambientMap B hc l s z hz)
    (interior (imageDomain (CarrierNative.inheritedLift B hc l s z hz).group
      (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))) := by
  intro p hp q hq he
  obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective (CarrierNative.inheritedLift B hc l s z hz).group p
  obtain ⟨y, rfl⟩ := OrbitSurface.projection_surjective (CarrierNative.inheritedLift B hc l s z hz).group q
  have hx : x ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) := by
    change x ∈ OrbitSurface.projection (CarrierNative.inheritedLift B hc l s z hz).group ⁻¹'
      interior (imageDomain (CarrierNative.inheritedLift B hc l s z hz).group
        (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) at hp
    rw [preimage_interior _ _ (CarrierNative.core_invariant B hc l s z hz)] at hp
    exact hp
  have hy : y ∈ interior (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)) := by
    change y ∈ OrbitSurface.projection (CarrierNative.inheritedLift B hc l s z hz).group ⁻¹'
      interior (imageDomain (CarrierNative.inheritedLift B hc l s z hz).group
        (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz))) at hq
    rw [preimage_interior _ _ (CarrierNative.core_invariant B hc l s z hz)] at hq
    exact hq
  change B.surface.project x = B.surface.project y at he
  obtain ⟨a, ha, hay⟩ := (original_projection_fibers_on_core_interior B hc l s z hz x y hx hy).mp he
  have haNative : (a : SL(2, ℝ)) ∈ (CarrierNative.inheritedLift B hc l s z hz).group := by
    rw [CarrierNative.inheritedLift_group_eq]
    exact ⟨a, ha, rfl⟩
  exact (OrbitSurface.projection_eq_iff _ x y).mpr ⟨⟨a, haNative⟩, hay⟩

variable (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬WP.External.ShortFillingGeometry.SimpleTrace B γ)

/-- The literal physical interior subset on the actual constructed core
point type, before any formal-boundary label dictionary is supplied. -/
def actualCoreInterior : Set (FGCore.actualCoreSurface B hc l s z hz N hN hNon).Point :=
  {p | p.val ∈ interior (imageDomain (CarrierNative.inheritedLift B hc l s z hz).group
    (CoreCover.coreDomain (CarrierHull.carrierPSLGroup B hc l s z hz)))}

/-- Actual interior-injectivity clause for the actual finite-area core and
its SAME original source point map. The intrinsic primitive/boundary
catalogue is a separate remaining construction. -/
theorem actualCoreToSource_interior_injective :
    Set.InjOn (FGCore.actualCoreToSource B hc l s z hz N hN hNon)
      (actualCoreInterior B hc l s z hz N hN hNon) := by
  intro p hp q hq he
  apply Subtype.ext
  exact ambientMap_injOn_coreInterior B hc l s z hz hp hq he

end WP.V5.Stage1.CoreEmbedding
