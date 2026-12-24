import Papers.WP.Proof.External.Classical.ActualClosedHilbertDifference

/-! Coordinate expression for the scalar endomorphism in a pulled line frame. -/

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


theorem frame_scalar_twist (e : F.over U ≅ (unit W).over U) (s : F ⟶ unit W)
    (r : Γ(W, U)) :
    frameCoefficientEquiv W F (unit W) e le_rfl
      ((twistMap F s).app U
        (Scheme.Modules.Hom.app (actualRankOneScalarEnd F) U r)) =
        (show Γ(W, U) from inverseChartRatio e s * r) := by
  let L : Γ(homSheaf W F F, U) →ₗ[Γ(W, U)] Γ(W, U) :=
    (frameCoefficientEquiv W F (unit W) e le_rfl).toLinearMap.comp
      ((twistMap F s).val.app (op U)).hom
  have h : L (𝟙 (F.over U)) = inverseChartRatio e s := by
    change frameCoefficientEquiv W F (unit W) e le_rfl
      ((twistMap F s).app U (𝟙 (F.over U))) = _
    rw [twistMap_app, Category.id_comp]
    change unitSectionEquiv W (unit W) U (restrict W _ _ le_rfl e.inv ≫ s.over U) = _
    rw [restrict_self]
    rfl
  change L (r • (𝟙 (F.over U))) = inverseChartRatio e s * r
  rw [map_smul, h, smul_eq_mul, mul_comm]

set_option maxRecDepth 4000 in
-- Identify the two module presentations of sections on an inverse image open.
theorem frame_projection_value (t : T ⟶ W) (e : F.over U ≅ (unit W).over U)
    (s : F ⟶ unit W) (z : Γ(directUnit t, U))
    (w : HomSection W F
      ((Scheme.Modules.pushforward t).obj ((Scheme.Modules.pullback t).obj F)) U)
    (hw : (projectionMap t F ((Scheme.Modules.pullback t).obj F)).app U w =
      Scheme.Modules.Hom.app (actualRankOneScalarEnd ((Scheme.Modules.pullback t).obj F))
        (t ⁻¹ᵁ U) z) :
    frameCoefficientEquiv W F (directUnit t) e le_rfl
      ((twistMap F ((Scheme.Modules.pushforward t).map (pullInverseSection t s))).app U w) =
        inverseChartRatio e s • z := by
  let L := (Scheme.Modules.pullback t).obj F
  let A := (Scheme.Modules.pushforward t).obj L
  let g := (Scheme.Modules.pushforward t).map (pullInverseSection t s)
  have hf := projectionMap_frame t F L e le_rfl w
  rw [hw] at hf
  rw [twistMap_app]
  change g.app U (frameCoefficientEquiv W F A e le_rfl w) = _
  refine (congrArg (g.app U) hf.symm).trans ?_
  have h := frame_scalar_twist (pulledFrame W F e t) (pullInverseSection t s) z
  rw [inverseChartRatio_pull] at h
  rw [twistMap_app] at h
  exact h

end GradedSections
end WP.NefFoundations
