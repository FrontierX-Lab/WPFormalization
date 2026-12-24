import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.EmbeddedEndCutoffSupport
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalEndLocalTransport

/-! An original cyclic end cutoff has closed support in the actual
surface as soon as the same descended cutoff is supported inside its
embedded image. -/

noncomputable section
set_option autoImplicit false

open Set Topology
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel

/-- Closed embedding of the original cutoff support used in the
original graph commutator, without a compactness hypothesis on the end. -/
theorem actual_end_cutoff_support_closedEmbedding
    (H G : Subgroup SL(2,ℝ)) (hHG : H ≤ G)
    [DiscreteTopology H] [IsCancelSMul H ℍ] [DiscreteTopology G] [IsCancelSMul G ℍ]
    (V : Set ℍ) (hV : IsOpen V)
    (hL : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection G x = OrbitSurface.projection G y →
      OrbitSurface.projection H x = OrbitSurface.projection H y)
    (f : OrbitSurface H → ℂ) (g : OrbitSurface G → ℂ)
    (hf : tsupport f ⊆ OrbitSurface.projection H '' V)
    (hg : tsupport g ⊆ OrbitSurface.projection G '' V)
    (hEq : ∀ x ∈ V, f (OrbitSurface.projection H x) = g (OrbitSurface.projection G x)) :
    Topology.IsClosedEmbedding (fun x : tsupport f =>
      SubgroupLoops.inclusion H G hHG x.val) := by
  obtain ⟨E,hE⟩ := end_inclusion_homeomorph H G hHG V hV hL
  let X := OrbitSurface.projection H '' V
  let Y := OrbitSurface.projection G '' V
  have hX : IsOpen X := (OrbitSurface.isOpenQuotientMap_projection H).isOpenMap _ hV
  have hY : IsOpen Y := (OrbitSurface.isOpenQuotientMap_projection G).isOpenMap _ hV
  have hEq' (x : X) : f x = g (E x) := by
    obtain ⟨z,hz,hz'⟩ := x.property
    rw [show (E x : OrbitSurface G) = SubgroupLoops.inclusion H G hHG x.val from hE x,
      ← hz',SubgroupLoops.inclusion_projection]
    exact hEq z hz
  have h := isClosedEmbedding_of_agreeing_open_end_cutoffs X Y hX hY E f g hf hg hEq'
  convert h using 1
  ext x
  exact (hE ⟨x.val,hf x.property⟩).symm

end WP.V5.Spectral.SchulzeExact
