import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedMetricTrace

/-! Composition of the genuine maps between pulled-back conormal modules
for two composable squares of marked sections. -/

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
local notation "H" => Scheme.Modules.pullbackCongr

private def path (M : C₀.Modules) (h : σ₁ ≫ f₁ = g₁ ≫ σ₀) :=
  (K g₁ σ₀).hom.app M ≫ (H h.symm).hom.app M ≫ (K σ₁ f₁).inv.app M

private theorem path_naturality {M N : C₀.Modules} (a : M ⟶ N) :
    (P g₁).map ((P σ₀).map a) ≫ path σ₀ σ₁ f₁ g₁ N h₁ =
      path σ₀ σ₁ f₁ g₁ M h₁ ≫ (P σ₁).map ((P f₁).map a) := by
  unfold path
  rw [← Functor.comp_map, NatTrans.naturality_assoc, NatTrans.naturality_assoc,
    NatTrans.naturality, Category.assoc, Category.assoc]
  rfl

private theorem congr_trans {X Y : Scheme.{0}} {a b c : X ⟶ Y} (h : a = b) (h' : b = c)
    (M : Y.Modules) : (H h).hom.app M ≫ (H h').hom.app M = (H (h.trans h')).hom.app M := by
  subst b c
  simp [Scheme.Modules.pullbackCongr]

private theorem path_comp (M : C₀.Modules) :
    (P g₂).map (path σ₀ σ₁ f₁ g₁ M h₁) ≫
      path σ₁ σ₂ f₂ g₂ ((P f₁).obj M) h₂ ≫ (P σ₂).map ((K f₂ f₁).hom.app M) =
    (K g₂ g₁).hom.app ((P σ₀).obj M) ≫ path σ₀ σ₂ (f₂ ≫ f₁) (g₂ ≫ g₁) M
      (compositeSquare σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂) := by
  apply (cancel_mono ((K σ₂ (f₂ ≫ f₁)).hom.app M)).mp
  simp only [path, Functor.map_comp, Category.assoc (obj := B₂.Modules)]
  rw [pullbackComp_assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app,
    pullbackComp_congr_left, ← reassoc_of% (pullbackComp_assoc g₂ σ₁ f₁ M),
    ← Functor.map_comp_assoc (P g₂) ((K σ₁ f₁).inv.app M),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% (pullbackComp_congr_right g₂ h₁.symm M),
    reassoc_of% (pullbackComp_assoc g₂ g₁ σ₀ M), congr_trans, Category.comp_id]

theorem conormal_comp :
    (P g₂).map (conormalMap σ₀ σ₁ f₁ g₁ h₁) ≫ conormalMap σ₁ σ₂ f₂ g₂ h₂ =
    (K g₂ g₁).hom.app (conormal σ₀) ≫ conormalMap σ₀ σ₂ (f₂ ≫ f₁) (g₂ ≫ g₁)
      (compositeSquare σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂) := by
  change (P g₂).map (path σ₀ σ₁ f₁ g₁ (ideal σ₀) h₁ ≫ (P σ₁).map
    (WP.Geometry.SectionConormal.Comparison.beta σ₀ σ₁ f₁ g₁ h₁)) ≫ path σ₁ σ₂ f₂ g₂ (ideal σ₁) h₂ ≫
    (P σ₂).map (WP.Geometry.SectionConormal.Comparison.beta σ₁ σ₂ f₂ g₂ h₂) =
    (K g₂ g₁).hom.app ((P σ₀).obj (ideal σ₀)) ≫
    path σ₀ σ₂ (f₂ ≫ f₁) (g₂ ≫ g₁) (ideal σ₀)
      (compositeSquare σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂) ≫ (P σ₂).map
    (WP.Geometry.SectionConormal.Comparison.beta σ₀ σ₂ (f₂ ≫ f₁) (g₂ ≫ g₁)
      (compositeSquare σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂))
  rw [Functor.map_comp, Category.assoc,
    reassoc_of% (path_naturality σ₁ σ₂ f₂ g₂ h₂
      (WP.Geometry.SectionConormal.Comparison.beta σ₀ σ₁ f₁ g₁ h₁)),
    ← beta_comp σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂,
    ← reassoc_of% (path_comp σ₀ σ₁ σ₂ f₁ g₁ h₁ f₂ g₂ h₂ (ideal σ₀))]
  simp only [Functor.map_comp]
  rw [← Functor.map_comp_assoc (P σ₂) ((K f₂ f₁).hom.app (ideal σ₀)),
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
