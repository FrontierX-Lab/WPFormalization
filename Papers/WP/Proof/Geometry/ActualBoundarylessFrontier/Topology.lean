import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Closure

set_option autoImplicit false
open Set Topology
namespace WP.V5.Stage1.BoundarylessFrontier

/-- If a relatively embedded region is genuinely OPEN in the ambient
space, its ambient frontier has no extra whole-subspace boundary term. -/
theorem closedEmbedding_frontier_open_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsClosedEmbedding f) (C : Set X) (hopen : IsOpen (f '' C)) :
    frontier (f '' C) ⊆ f '' frontier C := by
  intro y hy
  have hcl : y ∈ f '' closure C := hf.closure_image_eq C ▸ hy.1
  obtain ⟨x,hx,rfl⟩ := hcl
  refine ⟨x,⟨hx,?_⟩,rfl⟩
  intro hi
  apply hy.2
  rw [hopen.interior_eq]
  exact ⟨x,interior_subset hi,rfl⟩

end WP.V5.Stage1.BoundarylessFrontier
