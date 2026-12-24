import Papers.WP.Proof.Local.HullComponents.Components

noncomputable section
set_option autoImplicit false
open Set Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Local.HullComponents
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.External.ShortSupportingPieceGeometry

lemma hull_closed (W : Set UpperHalfPlane) : IsClosed (closedGeodesicHull W) := by
  apply isClosed_sInter
  intro C hC
  exact hC.1

/-- Closed actual hyperbolic convex sets with nonempty interior are the
closure of their interior. The true Klein embedding transfers the standard
convex result, retaining the actual open disk rather than adding ideal points. -/
theorem closure_interior_eq_of_closed_convex (C : Set UpperHalfPlane) (hc : IsClosed C)
    (hconv : geodesicallyConvex C) (hne : (interior C).Nonempty) : closure (interior C)=C := by
  have he : IsEmbedding klein := by
    change IsEmbedding ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact IsEmbedding.subtypeVal.comp kleinHomeomorph.isEmbedding
  have ho : IsOpenMap klein := by
    change IsOpenMap ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  have hi : klein '' interior C=interior (klein '' C) := by
    apply Subset.antisymm (ho.image_interior_subset C)
    intro w hw
    obtain ⟨z,hz,rfl⟩ := interior_subset hw
    refine ⟨z,?_,rfl⟩
    have hp : z ∈ klein ⁻¹' interior (klein '' C) := hw
    rw [ho.preimage_interior_eq_interior_preimage he.continuous,
      Set.preimage_image_eq _ he.injective] at hp
    exact hp
  have hneK : (interior (klein '' C)).Nonempty := hi ▸ hne.image klein
  have hKC := (convex_klein_image C hconv).closure_interior_eq_closure_of_nonempty_interior hneK
  rw [he.closure_eq_preimage_closure_image (interior C),hi,hKC,
    ←he.closure_eq_preimage_closure_image C,hc.closure_eq]

lemma hull_closure_interior (W : Set UpperHalfPlane)
    (hne : (interior (closedGeodesicHull W)).Nonempty) :
    closure (interior (closedGeodesicHull W))=closedGeodesicHull W :=
  closure_interior_eq_of_closed_convex _ (hull_closed W) (hull_convex W) hne

end WP.V5.Local.HullComponents
