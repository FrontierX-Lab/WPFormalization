import Papers.WP.Proof.External.Classical.ActualTensorFrameReadout

/-! Multiplying a global section by the fixed frame of the other
factor preserves its chart ratio in the product frame. -/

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

variable (e : L.over U ≅ (unit W).over U) (f : M.over U ≅ (unit W).over U)

theorem tensor_ratio_first (s : L ⟶ unit W) (p : M ⟶ unit W)
    (hp : p.over U = f.hom) :
    inverseChartRatio (tensorOverFrame e f) (sectionContraction s M ≫ p) =
      inverseChartRatio e s := by
  let J := op (Over.mk (𝟙 U))
  let z := (1 : Γ(W, U))
  let v : HomSection W (lineDual L) M U := (tensorOverFrame e f).inv.val.app J z
  change (p.over U).val.app J
    (unitSectionEquiv W M U ((sectionIntoDual s).over U ≫ v ≫ 𝟙 _)) = _
  rw [hp, Category.comp_id]
  change f.hom.val.app J (v.val.app J ((sectionIntoDual s).val.app (op U) z)) = _
  have hv : v = (overHomFrameIso W L (unit W) e).hom ≫ f.inv := tensorOverFrame_unit e f
  unfold z
  rw [sectionIntoDual_unit, hv]
  change (f.inv ≫ f.hom).val.app J
    ((overHomFrameIso W L (unit W) e).hom.val.app J (s.over U)) = _
  rw [Iso.inv_hom_id]
  exact dual_coordinate e s

theorem tensor_ratio_second (s : L ⟶ unit W) (hs : s.over U = e.hom)
    (p : M ⟶ unit W) :
    inverseChartRatio (tensorOverFrame e f) (sectionContraction s M ≫ p) =
      inverseChartRatio f p := by
  let D := overHomFrameIso W (lineDual L) M (overHomFrameIso W L (unit W) e)
  change unitSectionEquiv W (unit W) U
    ((f.inv ≫ D.inv) ≫ (sectionContraction s M).over U ≫ p.over U) = _
  rw [sectionContraction_frame s e M hs, Category.assoc, Iso.inv_hom_id_assoc]
  rfl


end GradedSections
end WP.NefFoundations
