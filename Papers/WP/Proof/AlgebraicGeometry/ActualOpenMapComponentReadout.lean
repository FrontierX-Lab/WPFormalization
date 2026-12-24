import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-! The inverse image of an actual irreducible component under an open
map is made up of actual components of a Noetherian source. -/

noncomputable section
set_option autoImplicit false

open TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A point above an original component under a continuous open map
belongs to some component lying entirely over that original component. -/
theorem exists_component_subset_preimage_of_openMap {A B : Type}
    [TopologicalSpace A] [TopologicalSpace B] [NoetherianSpace A] [QuasiSober B]
    (f : A → B) (hf : Continuous f) (ho : IsOpenMap f)
    (Z : Set B) (hZ : Z ∈ irreducibleComponents B) (x : A) (hx : f x ∈ Z) :
    ∃ W ∈ irreducibleComponents A, x ∈ W ∧ closure (f '' W) = Z := by
  let F := {W ∈ irreducibleComponents A | x ∉ W}
  have hF : F.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  let U := (⋃₀ F)ᶜ
  have hClosed : IsClosed (⋃₀ F) := by
    rw [Set.sUnion_eq_biUnion]
    exact hF.isClosed_biUnion fun W hW => isClosed_of_mem_irreducibleComponents W hW.1
  have hU : IsOpen U := hClosed.isOpen_compl
  have hxU : x ∈ U := fun ⟨W, hW, hxW⟩ => hW.2 hxW
  let z := hZ.1.genericPoint
  have hz : IsGenericPoint z Z :=
    hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have hzU : z ∈ f '' U := (hz.mem_open_set_iff (ho U hU)).mpr
    ⟨f x, hx, Set.mem_image_of_mem f hxU⟩
  obtain ⟨y, hyU, hy⟩ := hzU
  let W := irreducibleComponent y
  have hW := irreducibleComponent_mem_irreducibleComponents y
  have hyW : y ∈ W := mem_irreducibleComponent
  have hxW : x ∈ W := by
    by_contra h
    exact hyU ⟨W, ⟨hW, h⟩, hyW⟩
  have hGen : z ∈ closure (f '' W) := subset_closure ⟨y, hyW, hy⟩
  have hSub : Z ⊆ closure (f '' W) := (hz.mem_closed_set_iff isClosed_closure).mp hGen
  exact ⟨W, hW, hxW, (hZ.2 (hW.1.image f hf.continuousOn).closure hSub).antisymm hSub⟩

end WP.AlgebraicGeometry.MarkedCurves
