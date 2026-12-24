import Papers.WP.Proof.Local.NativeWordHull.Reference

noncomputable section
set_option autoImplicit false
universe u v
open Set
namespace WP.V5.Local.NativeWordHull

/-- A continuous finite compact graph partition descends to a true clopen
support partition when its two pieces map inside and outside that support.
No injectivity of the closed-core map is required. -/
lemma compact_partition_image_clopen {X : Type u} {Z : Type v}
    [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
    (f : X → Z) (hf : Continuous f) (I O : Set X) (hI : IsCompact I) (hO : IsCompact O)
    (G Y : Set Z) (hG : f '' I ∪ f '' O=G)
    (hi : ∀ x ∈ I, f x ∈ Y) (ho : ∀ x ∈ O, f x ∉ Y) :
    IsClopen {z : G | z.val ∈ Y} := by
  have heI : {z : G | z.val ∈ Y}={z : G | z.val ∈ f '' I} := by
    ext z
    change z.val ∈ Y ↔ z.val ∈ f '' I
    have hz : z.val ∈ f '' I ∪ f '' O := hG.symm.subset z.property
    constructor
    · intro hzY
      rcases hz with hzI | ⟨x,hx,he⟩
      · exact hzI
      · exact False.elim (ho x hx (he.symm ▸ hzY))
    · rintro ⟨x,hx,he⟩
      exact he ▸ hi x hx
  have heO : ({z : G | z.val ∈ Y})ᶜ={z : G | z.val ∈ f '' O} := by
    ext z
    change z.val ∉ Y ↔ z.val ∈ f '' O
    have hz : z.val ∈ f '' I ∪ f '' O := hG.symm.subset z.property
    constructor
    · intro hzY
      rcases hz with ⟨x,hx,he⟩ | hzO
      · exact False.elim (hzY (he ▸ hi x hx))
      · exact hzO
    · rintro ⟨x,hx,he⟩
      exact he ▸ ho x hx
  constructor
  · rw [heI]
    exact (hI.image hf).isClosed.preimage continuous_subtype_val
  · apply isClosed_compl_iff.mp
    rw [heO]
    exact (hO.image hf).isClosed.preimage continuous_subtype_val

end WP.V5.Local.NativeWordHull
