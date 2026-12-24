import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.OpenQuotient

/-! A local saturation statement along the actual closure is sufficient
for homeomorphic descent in the noncompact exterior case. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
universe u v w

namespace WP.V5.Stage1.SupportRelativeCandidate

/-- Suppose two actual projection maps factor through one another, and
have identical fibers on the chosen subset after the first projection.
Local saturation in the original covering then makes the restricted
factor map a genuine homeomorphism onto the literal second image. -/
theorem homeomorph_projection_images_of_locally_saturated
    {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z]
    (q : X → Y) (r : X → Z) (f : Y → Z) (hq : Continuous q) (hr : IsOpenMap r)
    (hf : Continuous f) (hMaps : ∀ x, f (q x) = r x) (S : Set X)
    (hInj : InjOn f (q '' S))
    (hLocal : ∀ x ∈ S, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ O ∩ r ⁻¹' (r '' S) ⊆ S) :
    ∃ e : (q '' S) ≃ₜ (r '' S), ∀ a, (e a).val = f a.val := by
  have hMem (a : q '' S) : f a.val ∈ r '' S := by
    obtain ⟨x,hx,he⟩ := a.property
    exact ⟨x,hx,(hMaps x).symm.trans (congrArg f he)⟩
  let F (a : q '' S) : r '' S := ⟨f a.val,hMem a⟩
  have hF : Continuous F := (hf.comp continuous_subtype_val).subtype_mk _
  have hi : Injective F := fun a b h => Subtype.ext (hInj a.property b.property (congrArg Subtype.val h))
  have hs : Surjective F := by
    intro b
    obtain ⟨x,hx,he⟩ := b.property
    exact ⟨⟨q x,mem_image_of_mem q hx⟩,Subtype.ext ((hMaps x).trans he)⟩
  have ho : IsOpenMap F := by
    intro U hU
    obtain ⟨A,hA,hAU⟩ := IsInducing.subtypeVal.isOpen_iff.mp hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨x,hx,he⟩ := a.property
    obtain ⟨O,hO,hxO,hOS⟩ := hLocal x hx
    let B := r '' (O ∩ q ⁻¹' A)
    have hB : IsOpen B := hr _ (hO.inter (hA.preimage hq))
    have hxA : q x ∈ A := by
      have haA : a ∈ (Subtype.val : (q '' S) → Y) ⁻¹' A := hAU.symm ▸ ha
      exact he.symm ▸ haA
    have haB : (F a).val ∈ B := ⟨x,⟨hxO,hxA⟩,(hMaps x).symm.trans (congrArg f he)⟩
    apply Filter.mem_of_superset ((hB.preimage continuous_subtype_val).mem_nhds haB)
    intro b hb
    obtain ⟨y,⟨hyO,hyA⟩,hyB⟩ := hb
    have hyImg : r y ∈ r '' S := hyB.symm ▸ b.property
    have hyS : y ∈ S := hOS ⟨hyO,hyImg⟩
    let p : q '' S := ⟨q y,mem_image_of_mem q hyS⟩
    exact ⟨p,hAU ▸ (show p ∈ (Subtype.val : (q '' S) → Y) ⁻¹' A from hyA),
      Subtype.ext ((hMaps y).trans hyB)⟩
  exact ⟨(Equiv.ofBijective F ⟨hi,hs⟩).toHomeomorphOfContinuousOpen hF ho,fun _ => rfl⟩

end WP.V5.Stage1.SupportRelativeCandidate
