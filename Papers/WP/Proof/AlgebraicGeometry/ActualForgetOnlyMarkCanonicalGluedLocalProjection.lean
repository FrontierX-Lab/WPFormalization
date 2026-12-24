import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalLocalFlatReduced
import Papers.WP.Proof.AlgebraicGeometry.ActualGluedCurveFlatGeometricallyReduced

/-! The flat projection and geometrically reduced fibres of the original
local images descend through their Cartesian curve gluing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g : ℕ} (D : Scheme.GlueData.{0}) (R : D.J → Type)
  [∀ i, CommRing (R i)] [∀ i, IsLocalRing (R i)] [∀ i, IsNoetherianRing (R i)]
  [∀ i, Algebra ℂ (R i)]

private abbrev U (i : D.J) := Spec (CommRingCat.of (R i))

variable (a : ∀ i, U D R i ⟶ S) [∀ i, IsOpenImmersion (a i)]
  (p : ∀ i, D.U i ⟶ U D R i) (F : ∀ i, StableMarkedCurveFamily (U D R i) g 1)

/-- Gluing the original canonical images preserves flatness and geometric reducedness
using their actual local projections over the original base charts. -/
theorem actualForgetOnlyMarkCanonical_gluedLocalProjection_flatReduced (hRange : 2 < 2 * g)
    (hCover : ∀ x, ∃ i y, a i y = x)
    (hOver : ∀ i j, D.f i j ≫ p i ≫ a i = (D.t i j ≫ D.f j i) ≫ p j ≫ a j)
    (hOverlap : ∀ i j, (p i ≫ a i) ⁻¹ᵁ (a j).opensRange = (D.f i j).opensRange)
    (e : ∀ i, actualForgetOnlyMarkCanonicalLocalImage (F i) ≅ D.U i)
    (he : ∀ i, (e i).hom ≫ p i = actualForgetOnlyMarkCanonicalLocalProjection (F i)) :
    Flat (gluedCurveProjection D a p hOver) ∧
      GeometricallyReduced (gluedCurveProjection D a p hOver) := by
  apply gluedCurveProjection_flat_geometricallyReduced D a p hOver hCover hOverlap
  intro i
  obtain ⟨hFlat, hReduced⟩ := actualForgetOnlyMarkCanonicalLocalProjection_flatReduced (F i) hRange
  refine ⟨?_, ?_⟩
  · rwa [← he i, MorphismProperty.cancel_left_of_respectsIso (P := @Flat)] at hFlat
  · rw [GeometricallyReduced.eq_geometrically] at hReduced ⊢
    rwa [← he i,
      MorphismProperty.cancel_left_of_respectsIso (P := geometrically IsReduced)] at hReduced

end WP.AlgebraicGeometry.MarkedCurves
