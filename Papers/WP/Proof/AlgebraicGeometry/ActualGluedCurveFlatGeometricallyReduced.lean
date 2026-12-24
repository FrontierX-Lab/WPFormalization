import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverGluedCurve
import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-! Flatness and geometric reducedness for the projection of the actual curve gluing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} (D : Scheme.GlueData.{0}) {U : D.J → Scheme.{0}}
  (a : ∀ i, U i ⟶ S) [∀ i, IsOpenImmersion (a i)] (p : ∀ i, D.U i ⟶ U i)
  (hOver : ∀ i j, D.f i j ≫ p i ≫ a i = (D.t i j ≫ D.f j i) ≫ p j ≫ a j)

/-- Flatness and geometric reducedness descend through the literal Cartesian curve charts. -/
theorem gluedCurveProjection_flat_geometricallyReduced
    (hCover : ∀ x, ∃ i y, a i y = x)
    (hOverlap : ∀ i j, (p i ≫ a i) ⁻¹ᵁ (a j).opensRange = (D.f i j).opensRange)
    (hGeometry : ∀ i, Flat (p i) ∧ GeometricallyReduced (p i)) :
    Flat (gluedCurveProjection D a p hOver) ∧
      GeometricallyReduced (gluedCurveProjection D a p hOver) := by
  let q := gluedCurveProjection D a p hOver
  let C := gluedCurveBaseOpenCover D a hCover
  have hChart (i : D.J) : IsPullback (D.ι i) (p i) q (a i) :=
    (gluedCurveProjection_isPullback D a p hOver hOverlap i).flip
  constructor
  · apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @Flat) C).mpr
    intro i
    change Flat (pullback.snd q (a i))
    have hi := (hGeometry i).1
    rwa [← (hChart i).isoPullback_hom_snd,
      MorphismProperty.cancel_left_of_respectsIso (P := @Flat)] at hi
  · rw [GeometricallyReduced.eq_geometrically]
    apply (IsZariskiLocalAtTarget.iff_of_openCover (P := geometrically IsReduced) C).mpr
    intro i
    change geometrically IsReduced (pullback.snd q (a i))
    have hi : geometrically IsReduced (p i) := (hGeometry i).2.geometrically_isReduced
    rwa [← (hChart i).isoPullback_hom_snd,
      MorphismProperty.cancel_left_of_respectsIso (P := geometrically IsReduced)] at hi

end WP.AlgebraicGeometry.MarkedCurves
