import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousOn

noncomputable section
open Set

namespace WP.Topology.CompactClosedGluing

/-- Glue two ambient homeomorphisms on compact pieces. The prescribed image
of the overlap and equality on that overlap are exactly the compatibility
conditions used to prove injectivity of the resulting map. -/
theorem exists_glued_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] (S₁ S₂ : Set X) (T₁ T₂ : Set Y)
    (hS₁ : IsCompact S₁) (hS₂ : IsCompact S₂) (F₁ F₂ : X ≃ₜ Y)
    (hF₁ : F₁ '' S₁ = T₁) (hF₂ : F₂ '' S₂ = T₂)
    (hagree : EqOn F₁ F₂ (S₁ ∩ S₂))
    (hoverlap : F₁ '' (S₁ ∩ S₂) = T₁ ∩ T₂) :
    ∃ H : ↥(S₁ ∪ S₂) ≃ₜ ↥(T₁ ∪ T₂),
      (∀ x : ↥(S₁ ∪ S₂), x.val ∈ S₁ → (H x).val = F₁ x.val) ∧
      (∀ x : ↥(S₁ ∪ S₂), x.val ∈ S₂ → (H x).val = F₂ x.val) := by
  classical
  let f : X → Y := fun x => if x ∈ S₁ then F₁ x else F₂ x
  have hf₁ : EqOn f F₁ S₁ := fun x hx => by simp only [f,if_pos hx]
  have hf₂ : EqOn f F₂ S₂ := by
    intro x hx
    by_cases hx₁ : x ∈ S₁
    · simpa only [f,if_pos hx₁] using hagree ⟨hx₁,hx⟩
    · simp only [f,if_neg hx₁]
  have hcont : ContinuousOn f (S₁ ∪ S₂) :=
    (F₁.continuous.continuousOn.congr hf₁).union_of_isClosed
      (F₂.continuous.continuousOn.congr hf₂) hS₁.isClosed hS₂.isClosed
  have hmaps : MapsTo f (S₁ ∪ S₂) (T₁ ∪ T₂) := by
    rintro x (hx | hx)
    · rw [hf₁ hx]
      exact Or.inl (hF₁ ▸ mem_image_of_mem F₁ hx)
    · rw [hf₂ hx]
      exact Or.inr (hF₂ ▸ mem_image_of_mem F₂ hx)
  let φ : ↥(S₁ ∪ S₂) → ↥(T₁ ∪ T₂) := fun x => ⟨f x.val,hmaps x.property⟩
  have hφcont : Continuous φ := hcont.domRestrict.subtype_mk _
  have hcross (x y : X) (hx : x ∈ S₁) (hy : y ∈ S₂) (he : F₁ x = F₂ y) : x = y := by
    have hxy : F₁ x ∈ T₁ ∩ T₂ :=
      ⟨hF₁ ▸ mem_image_of_mem F₁ hx,he.symm ▸ (hF₂ ▸ mem_image_of_mem F₂ hy)⟩
    rw [← hoverlap] at hxy
    obtain ⟨z,hz,hzx⟩ := hxy
    have hzx' : z = x := F₁.injective hzx
    have hx₂ : x ∈ S₂ := hzx' ▸ hz.2
    apply F₂.injective
    exact (hagree ⟨hx,hx₂⟩).symm.trans he
  have hφinj : Function.Injective φ := by
    intro x y he
    have he' : f x.val = f y.val := congrArg (fun z : ↥(T₁ ∪ T₂) => z.val) he
    apply Subtype.ext
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · rw [hf₁ hx,hf₁ hy] at he'
      exact F₁.injective he'
    · rw [hf₁ hx,hf₂ hy] at he'
      exact hcross _ _ hx hy he'
    · rw [hf₂ hx,hf₁ hy] at he'
      exact (hcross _ _ hy hx he'.symm).symm
    · rw [hf₂ hx,hf₂ hy] at he'
      exact F₂.injective he'
  have hφsurj : Function.Surjective φ := by
    intro y
    rcases y.property with hy | hy
    · obtain ⟨x,hx,hxy⟩ := (show y.val ∈ F₁ '' S₁ by simpa only [hF₁] using hy)
      refine ⟨⟨x,Or.inl hx⟩,Subtype.ext ?_⟩
      exact (hf₁ hx).trans hxy
    · obtain ⟨x,hx,hxy⟩ := (show y.val ∈ F₂ '' S₂ by simpa only [hF₂] using hy)
      refine ⟨⟨x,Or.inr hx⟩,Subtype.ext ?_⟩
      exact (hf₂ hx).trans hxy
  have : CompactSpace ↥(S₁ ∪ S₂) := isCompact_iff_compactSpace.mp (hS₁.union hS₂)
  let H := IsHomeomorph.homeomorph φ
    (isHomeomorph_iff_continuous_bijective.mpr ⟨hφcont,hφinj,hφsurj⟩)
  exact ⟨H,fun _ hx => hf₁ hx,fun _ hx => hf₂ hx⟩

end WP.Topology.CompactClosedGluing
