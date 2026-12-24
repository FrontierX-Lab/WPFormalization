import Papers.WP.Proof.Local.ClusterHulls.ProjectedHulls

/-! A foreign closed geodesic avoiding the graph also avoids its filled
interior. In particular isolated simple annular words are not silently
absorbed into a different nonannular cluster. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.ClusterHulls
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
include hc

theorem foreign_trace_avoids_projected_hull (s : Finset B.curves.Primitive)
    (c : ConnectedComponents (B.surface.project ⁻¹' carrier B s))
    (γ : B.curves.Primitive) (hdisj : Disjoint (B.curves.trace γ) (carrier B s)) :
    Disjoint (B.curves.trace γ)
      (B.surface.project '' interior (closedGeodesicHull (liftedCarrierComponent B s c))) := by
  rw [Set.disjoint_left]
  rintro p ⟨q, hq, hqp⟩ ⟨y, hy, hyp⟩
  obtain ⟨g, hg⟩ := (B.surface.fibers q (hc ▸ mem_univ q) y (hc ▸ mem_univ y)).1
    (hqp.trans hyp.symm)
  let L : Set ℍ := g.val '' range (B.curves.representative γ).axis
  have hL : IsLine L := isLine_image g.val ⟨_, (B.curves.representative γ).isometry, rfl⟩
  have hLD : Disjoint L (lineUnion (componentLines B s c)) := by
    rw [lineUnion_componentLines B s hc c, Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hw
    apply Set.disjoint_left.mp hdisj ⟨z, hz, rfl⟩
    have hp := hw.1
    change B.surface.project (g.val z) ∈ carrier B s at hp
    rwa [project_deck B hc g z] at hp
  have hh := (Classical.line_hull_geometry (componentLines B s c)
    (componentLines_are_lines B s c)
    (Classical.componentLines_intersectionConnected B hc s c)).2 L hL hLD
  rw [lineUnion_componentLines B s hc c] at hh
  exact Set.disjoint_left.mp hh ⟨q, hq, hg⟩ hy

theorem foreign_trace_avoids_support (s : Finset B.curves.Primitive)
    (Ps : SupportingPieceData B s) (γ : B.curves.Primitive)
    (hdisj : Disjoint (B.curves.trace γ) (carrier B s)) :
    Disjoint (B.curves.trace γ) (Ps.piece.point '' intrinsicInterior Ps.piece.model) := by
  rw [Ps.image_eq_hull]
  exact foreign_trace_avoids_projected_hull B hc s Ps.liftComponent γ hdisj

end WP.V5.Local.ClusterHulls
