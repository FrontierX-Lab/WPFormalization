import Papers.WP.Proof.Local.ClusterHulls.Classical

/-! PROVED descent of ordinary plane convex geometry through the same
actual covering fibers. The disjointness of filled support interiors is a
conclusion, not an interface field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.ClusterHulls
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
include hc

theorem projected_hull_interiors_disjoint (s t : Finset B.curves.Primitive)
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B s))
    (d : ConnectedComponents (B.surface.project ⁻¹' carrier B t))
    (hdisj : Disjoint (carrier B s) (carrier B t)) :
    Disjoint (B.surface.project '' interior (closedGeodesicHull (liftedCarrierComponent B s c)))
      (B.surface.project '' interior (closedGeodesicHull (liftedCarrierComponent B t d))) := by
  rw [Set.disjoint_left]
  rintro p ⟨x, hx, hxp⟩ ⟨y, hy, hyp⟩
  obtain ⟨g, hg⟩ := (B.surface.fibers x (hc ▸ mem_univ x) y (hc ▸ mem_univ y)).1
    (hxp.trans hyp.symm)
  let A := componentLines B s c
  let D := componentLines B t d
  have hA : IntersectionConnected A := Classical.componentLines_intersectionConnected B hc s c
  have hD : IntersectionConnected D := Classical.componentLines_intersectionConnected B hc t d
  have hAD : Disjoint (lineUnion (moveFamily g.val A)) (lineUnion D) := by
    rw [lineUnion_move, lineUnion_componentLines B s hc c, lineUnion_componentLines B t hc d]
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hw
    apply Set.disjoint_left.mp hdisj hz.1
    have hp := hw.1
    change B.surface.project (g.val z) ∈ carrier B t at hp
    rwa [project_deck B hc g z] at hp
  have hLA : ∀ L ∈ moveFamily g.val A, IsLine L := by
    rintro _ ⟨L, hL, rfl⟩
    exact isLine_image g.val (componentLines_are_lines B s c L hL)
  have hh := (Classical.line_hull_geometry (moveFamily g.val A) hLA
    (intersectionConnected_move g.val hA)).1 D (componentLines_are_lines B t d) hD hAD
  rw [lineUnion_move, lineUnion_componentLines B s hc c,
    lineUnion_componentLines B t hc d, hull_interior_image] at hh
  exact Set.disjoint_left.mp hh ⟨x, hx, hg⟩ hy

/-- The filled-interior conclusion is now derived from literal hull
semantics, actual source fibers, and ordinary plane/covering lemmas. -/
theorem supporting_interiors_disjoint (s t : Finset B.curves.Primitive)
    (Ps : SupportingPieceData B s) (Pt : SupportingPieceData B t)
    (hdisj : Disjoint (carrier B s) (carrier B t)) :
    Disjoint (Ps.piece.point '' WP.External.ShortFillingGeometry.intrinsicInterior Ps.piece.model)
      (Pt.piece.point '' WP.External.ShortFillingGeometry.intrinsicInterior Pt.piece.model) := by
  rw [Ps.image_eq_hull, Pt.image_eq_hull]
  exact projected_hull_interiors_disjoint B hc s t Ps.liftComponent Pt.liftComponent hdisj

end WP.V5.Local.ClusterHulls
