import Papers.WP.Proof.Geometry.ActualCarrierCore.Equality

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CoreInterior
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- Interior connectivity is proved through the actual Klein embedding,
without a topological-type or supporting-piece hypothesis. -/
theorem geodesic_convex_interior_preconnected (C : Set ℍ) (hC : GeodesicallyConvex C) :
    IsPreconnected (interior C) := by
  have he : IsEmbedding klein := by
    change IsEmbedding ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact IsEmbedding.subtypeVal.comp kleinHomeomorph.isEmbedding
  have ho : IsOpenMap klein := by
    change IsOpenMap ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ∘ kleinHomeomorph)
    exact isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  have hi : klein '' interior C = interior (klein '' C) := by
    apply Subset.antisymm (ho.image_interior_subset C)
    intro w hw
    obtain ⟨z, hz, rfl⟩ := interior_subset hw
    refine ⟨z, ?_, rfl⟩
    have hp : z ∈ klein ⁻¹' interior (klein '' C) := hw
    rw [ho.preimage_interior_eq_interior_preimage he.continuous,
      Set.preimage_image_eq _ he.injective] at hp
    exact hp
  apply he.isInducing.isPreconnected_image.mp
  rw [hi]
  exact (convex_klein_image C hC).interior.isPreconnected

end WP.V5.Stage1.CoreInterior
