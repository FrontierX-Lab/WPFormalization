import Papers.WP.Proof.Local.ClusterHulls.LineHullDisjoint

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane
namespace WP.V5.Local.ClusterHulls.Classical
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

theorem line_hull_geometry (A : LineFamily)
    (hLA : ∀ L ∈ A, IsLine L) (hA : IntersectionConnected A) :
    (∀ D : LineFamily, (∀ L ∈ D, IsLine L) → IntersectionConnected D →
      Disjoint (lineUnion A) (lineUnion D) →
      Disjoint (interior (closedGeodesicHull (lineUnion A)))
        (interior (closedGeodesicHull (lineUnion D)))) ∧
    (∀ L : Set ℍ, IsLine L → Disjoint L (lineUnion A) →
      Disjoint L (interior (closedGeodesicHull (lineUnion A)))) :=
  ⟨fun D hLD hD hDis => lineHulls_interiors_disjoint A D hLA hA hLD hD hDis,
    fun L hL hDis => line_disjoint_hull_interior A hA hLA hL hDis⟩

end WP.V5.Local.ClusterHulls.Classical
