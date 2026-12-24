import Papers.WP.Proof.External.Classical.ActualGradedSurjectiveCoordinate

/-! A twist map in a local frame acts by the ordinary scalar of the chosen section. -/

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


private theorem unit_value {F : W.Modules} (v : HomSection W (unit W) F U) (r : Γ(W, U)) :
    v.val.app (op (Over.mk (𝟙 U))) r = r • unitSectionEquiv W F U v := by
  let g : Γ(W, U) →ₗ[Γ(W, U)] Γ(F, U) :=
    (v.val.app (op (Over.mk (𝟙 U)))).hom
  change g r = r • g 1
  rw [← map_smul, smul_eq_mul, mul_one]

theorem mulSection_scalar (p : lineDual P ⟶ unit W) (F : W.Modules)
    (e : (lineDual P).over U ≅ (unit W).over U) (x : Γ(F, U)) :
    frameCoefficientEquiv W (lineDual P) F e le_rfl ((mulSection p F).app U x) =
      (show Γ(W, U) from frameCoefficientEquiv W (lineDual P) (unit W) e le_rfl (p.over U)) •
        x := by
  rw [mulSection_apply]
  let r : Γ(W, U) :=
    frameCoefficientEquiv W (lineDual P) (unit W) e le_rfl (p.over U)
  let v := (unitSectionEquiv W F U).symm x
  exact (unit_value v r).trans (congrArg (r • ·) ((unitSectionEquiv W F U).apply_symm_apply x))

theorem mulSection_on_frame (p s : lineDual P ⟶ unit W) (F : W.Modules)
    (e : (lineDual P).over U ≅ (unit W).over U) (x : Γ(F, U)) :
    (mulSection s ((lineStep P).obj F)).app U ((mulSection p F).app U x) =
      (mulSection p ((lineStep P).obj F)).app U ((mulSection s F).app U x) := by
  apply (frameCoefficientEquiv W (lineDual P) ((lineStep P).obj F) e le_rfl).injective
  apply (frameCoefficientEquiv W (lineDual P) F e le_rfl).injective
  rw [mulSection_scalar s, mulSection_scalar p ((lineStep P).obj F), map_smul, map_smul,
    mulSection_scalar p, mulSection_scalar s, smul_comm]

end GradedSections
end WP.NefFoundations
