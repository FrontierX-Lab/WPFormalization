import Papers.WP.Proof.Local.FunnelMover.Frontier
import Papers.WP.Proof.External.HyperbolicSurfacePacking

noncomputable section
set_option autoImplicit false
universe u
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Local.FunnelMover
open WP.External.HyperbolicPacking

/-- The actual source fiber/domain laws separate projected interior and
frontier. This is ordinary pointwise geometry, derived from the SAME deck
isometries; no area/interface assumption is used. -/
theorem source_projected_interior_frontier_disjoint (S : QuotientSurface.{u}) :
    Disjoint (S.project '' interior S.domain) (S.project '' frontier S.domain) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  obtain ⟨g,hg⟩ := (S.fibers y (S.domain_closed.frontier_subset hy) x (interior_subset hx)).mp he
  have hImage : g.val '' S.domain=S.domain := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact S.invariant g z hz
    · intro z hz
      exact ⟨g.val.symm z,S.invariant g⁻¹ z hz,g.val.apply_symm_apply z⟩
  have hf := g.val.toHomeomorph.image_frontier S.domain
  change g.val '' frontier S.domain=frontier (g.val '' S.domain) at hf
  rw [hImage] at hf
  have hxF : x ∈ frontier S.domain := hf.subset ⟨y,hy,hg⟩
  exact Set.disjoint_left.mp disjoint_interior_frontier hx hxF

end WP.V5.Local.FunnelMover
