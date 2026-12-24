import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedCotangentAction

/-! Pasting the image of a frame on a marked conormal through any two
commuting section squares. No flatness of the second map is required. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {B₀ C₀ B₁ C₁ B₂ C₂ : Scheme.{0}}
  (σ₀ : B₀ ⟶ C₀) (σ₁ : B₁ ⟶ C₁) (σ₂ : B₂ ⟶ C₂)
  (f₁ : C₁ ⟶ C₀) (g₁ : B₁ ⟶ B₀) (h₁ : σ₁ ≫ f₁ = g₁ ≫ σ₀)
  (f₂ : C₂ ⟶ C₁) (g₂ : B₂ ⟶ B₁) (h₂ : σ₂ ≫ f₂ = g₂ ≫ σ₁)


local notation "P" => Scheme.Modules.pullback
local notation "K" => Scheme.Modules.pullbackComp

theorem paste_frame (r : unit B₀ ≅ conormal σ₀) :
    sectionImage g₂ ((framePullback g₁ r).hom ≫ conormalMap σ₀ σ₁ f₁ g₁ h₁) ≫
      conormalMap σ₁ σ₂ f₂ g₂ h₂ =
    (framePullback (g₂ ≫ g₁) r).hom ≫ conormalMap σ₀ σ₂ (f₂ ≫ f₁) (g₂ ≫ g₁)
      (compositeSquare σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂) := by
  rw [sectionImage, Functor.map_comp, Category.assoc, Category.assoc, conormal_comp]
  have h := congrArg Iso.hom (framePullback_comp g₂ g₁ r)
  rw [← h, Iso.trans_hom, Category.assoc, Iso.app_hom]
  rfl

theorem paste_frame_eq (r : unit B₀ ≅ conormal σ₀)
    {f : C₂ ⟶ C₀} {g : B₂ ⟶ B₀} (hf : f₂ ≫ f₁ = f) (hg : g₂ ≫ g₁ = g)
    (h : σ₂ ≫ f = g ≫ σ₀) :
    sectionImage g₂ ((framePullback g₁ r).hom ≫ conormalMap σ₀ σ₁ f₁ g₁ h₁) ≫
      conormalMap σ₁ σ₂ f₂ g₂ h₂ =
    (framePullback g r).hom ≫ conormalMap σ₀ σ₂ f g h := by
  subst f g
  exact paste_frame σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂ r

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
