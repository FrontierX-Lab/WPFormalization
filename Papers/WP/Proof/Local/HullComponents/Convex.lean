import Papers.WP.Proof.Local.HullComponents.Plane
import Papers.WP.Proof.Geometry.ActualCoreInterior.Convex

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.HullComponents
open WP.External.ShortSupportingPieceGeometry

/-- The literal closed hull is convex along actual physical isometric lines. -/
lemma hull_convex (W : Set UpperHalfPlane) : geodesicallyConvex (closedGeodesicHull W) := by
  intro a ha s t hs ht r hr
  rw [closedGeodesicHull,mem_sInter]
  intro K hK
  exact hK.2.1 a ha s t ((mem_sInter.mp hs) K hK) ((mem_sInter.mp ht) K hK) r hr

/-- True interior connectivity, reusing the uniquely owned actual Klein
convex-interior proof. No supporting-piece or paper conclusion is a premise. -/
lemma hull_interior_preconnected (W : Set UpperHalfPlane) : IsPreconnected (interior (closedGeodesicHull W)) :=
  WP.V5.Stage1.CoreInterior.geodesic_convex_interior_preconnected _ (hull_convex W)

end WP.V5.Local.HullComponents
