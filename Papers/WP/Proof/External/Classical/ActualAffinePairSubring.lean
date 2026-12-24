import Papers.WP.Proof.External.Classical.ActualInteriorConeCover

/-! A subring containing both coordinate images contains the image
of the affine product. This uses the universal property on rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


open Filter
open scoped Topology

variable {B : Type} [CommRing B] [Algebra ℝ B] {I : B →ₗ[ℝ] ℝ} {x y : B}
    {L M : W.Modules} {u k d n : ℕ} {a : ℝ}
    (hl : HasUnitFrames L) (hm : HasUnitFrames M)

theorem pushout_subring {U V R T S : CommRingCat.{0}} {u : R ⟶ U} {v : R ⟶ V}
    {p : U ⟶ T} {r : V ⟶ T} (h : IsPushout u v p r) (z : T ⟶ S)
    (D : Subring S) (hu : ∀ x, (p ≫ z) x ∈ D) (hv : ∀ y, (r ≫ z) y ∈ D)
    (t : T) : z t ∈ D := by
  let A : U ⟶ CommRingCat.of D := CommRingCat.ofHom ((p ≫ z).hom.codRestrict D hu)
  let B : V ⟶ CommRingCat.of D := CommRingCat.ofHom ((r ≫ z).hom.codRestrict D hv)
  let i : CommRingCat.of D ⟶ S := CommRingCat.ofHom D.subtype
  have h₁ : A ≫ i = p ≫ z := rfl
  have h₂ : B ≫ i = r ≫ z := rfl
  have he : u ≫ A = v ≫ B := by
    ext x
    exact ConcreteCategory.congr_hom (show u ≫ p ≫ z = v ≫ r ≫ z by
      rw [← Category.assoc, h.w, Category.assoc]) x
  have hh : h.desc A B he ≫ i = z := by
    apply h.hom_ext
    · rw [← Category.assoc, h.inl_desc, h₁]
    · rw [← Category.assoc, h.inr_desc, h₂]
  rw [← hh]
  exact (h.desc A B he t).property


end GradedSections
end WP.NefFoundations
