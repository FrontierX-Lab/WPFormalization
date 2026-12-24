import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Limits

/-! Affine refinements in the original curve and in its common open. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {X Y S : Scheme.{0}} (f : Y ⟶ X) (i : S ⟶ Y)
  [IsOpenImmersion i] [IsOpenImmersion (i ≫ f)]

/-- An open of the common source has its precise affine image on
both actual targets. -/
theorem actualCommonOpen_image_preimage
    (h : f ⁻¹ᵁ (i ≫ f).opensRange ≤ i.opensRange) (W : S.Opens) :
    f ⁻¹ᵁ ((i ≫ f) ''ᵁ W) = i ''ᵁ W := by
  ext y
  constructor
  · intro hy
    have h₀ : y ∈ i.opensRange := h ((f.preimage_mono ((i ≫ f).image_le_opensRange W)) hy)
    obtain ⟨s, rfl⟩ := h₀
    obtain ⟨w, hw, he⟩ := hy
    have hws : w = s := (i ≫ f).isOpenEmbedding.injective he
    exact ⟨s, hws ▸ hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, rfl⟩

/-- A common open obtained as the inverse image of an original open
contains all inverse images of its own image in the original scheme. -/
theorem actualCommonOpen_pullback_preimage_range {Z : Scheme.{0}} (g : Z ⟶ X)
    [IsOpenImmersion g] [IsOpenImmersion (pullback.fst f g ≫ f)] :
    f ⁻¹ᵁ (pullback.fst f g ≫ f).opensRange ≤ (pullback.fst f g).opensRange := by
  have h : (pullback.fst f g ≫ f).opensRange ≤ g.opensRange := by
    intro z hz
    obtain ⟨w, hw⟩ := hz
    have he := congrArg (fun m : pullback f g ⟶ X ↦ m w) pullback.condition
    exact ⟨pullback.snd f g w, he.symm.trans hw⟩
  rw [Scheme.Hom.opensRange_pullbackFst]
  exact f.preimage_mono h

/-- For a genuine affine open of the common source, its two images
and their original preimages are the corresponding affine opens. -/
theorem actualCommonOpen_affine_image_preimage
    (h : f ⁻¹ᵁ (i ≫ f).opensRange ≤ i.opensRange) {W : S.Opens} (hW : IsAffineOpen W) :
    IsAffineOpen ((i ≫ f) ''ᵁ W) ∧ IsAffineOpen (f ⁻¹ᵁ ((i ≫ f) ''ᵁ W)) ∧
      IsAffineOpen ((i ≫ f) ⁻¹ᵁ ((i ≫ f) ''ᵁ W)) := by
  refine ⟨hW.image_of_isOpenImmersion _, ?_, ?_⟩
  · rw [actualCommonOpen_image_preimage f i h W]
    exact hW.image_of_isOpenImmersion _
  · rw [(i ≫ f).preimage_image_eq]
    exact hW

end AlgebraicGeometry
