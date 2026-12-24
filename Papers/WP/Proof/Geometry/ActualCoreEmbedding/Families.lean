import Papers.WP.Proof.Geometry.ActualCarrierChains.Source
import Papers.WP.Proof.Local.ClusterHulls.HullTransport

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoreEmbedding
open Set WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive) (z : ℍ)

include hc in
/-- Exact same-source deck covariance of the actual carrier PATH component. -/
theorem deck_image_pathCarrier (a : l.group) :
    deckAction l.group a '' CarrierHull.liftedPathCarrier B s z =
      CarrierHull.liftedPathCarrier B s (a • z) := by
  apply Subset.antisymm
  · rintro x ⟨y, hy, rfl⟩
    exact CarrierMonodromy.joinedIn_smul B.surface hc l (carrier B s) a hy
  · intro x hx
    have hy := CarrierMonodromy.joinedIn_smul B.surface hc l (carrier B s) a⁻¹ hx
    have hy' : a⁻¹ • x ∈ CarrierHull.liftedPathCarrier B s z := by
      change JoinedIn (B.surface.project ⁻¹' carrier B s) z (a⁻¹ • x)
      simpa only [inv_smul_smul] using hy
    exact ⟨a⁻¹ • x, hy', smul_inv_smul a x⟩

include hc in
theorem deck_hull_interior_image (a : l.group) :
    interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s (a • z))) =
      deckAction l.group a '' interior (closedGeodesicHull (CarrierHull.liftedPathCarrier B s z)) := by
  rw [← deck_image_pathCarrier B hc l s z a]
  exact ClusterHulls.hull_interior_image (deckAction l.group a) _

end WP.V5.Stage1.CoreEmbedding
