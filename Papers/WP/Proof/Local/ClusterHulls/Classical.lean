import Papers.WP.Proof.Local.ClusterHulls.PlaneOnly
import Papers.WP.Proof.Geometry.OriginalCarrierLineChains.Exact

noncomputable section
universe u v
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.ClusterHulls.Classical
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

theorem componentLines_intersectionConnected (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (s : Finset B.curves.Primitive)
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B s)) :
    IntersectionConnected (componentLines B s c) := by
  exact WP.V5.Stage1.OriginalChains.componentLines_intersectionConnected B hc s c

end WP.V5.Local.ClusterHulls.Classical
