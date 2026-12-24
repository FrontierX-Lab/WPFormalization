import Papers.WP.Proof.External.Classical.ActualAffineOverlapGeneration

/-! The unit generator in a tensor frame is the composite of the
induced dual frame with the inverse of the second frame. -/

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

def tensorOverFrame :
    ((lineStep L).obj M).over U ≅ (unit W).over U :=
  overHomFrameIso W (lineDual L) M (overHomFrameIso W L (unit W) e) ≪≫ f

theorem tensorOverFrame_unit :
    (tensorOverFrame e f).inv.val.app (op (Over.mk (𝟙 U))) (1 : Γ(W, U)) =
      (overHomFrameIso W L (unit W) e).hom ≫ f.inv := by
  let D := overHomFrameIso W L (unit W) e
  change restrict W (lineDual L) (unit W) le_rfl D.hom ≫
    (unitSectionEquiv W M U).symm (unitSectionEquiv W M U f.inv) = _
  rw [restrict_self, Equiv.symm_apply_apply]

theorem sectionIntoDual_unit (s : L ⟶ unit W) :
    (sectionIntoDual s).val.app (op U) (1 : Γ(W, U)) = s.over U := by
  change s.over U ≫ (unitSectionEquiv W (unit W) U).symm (1 : Γ(W, U)) ≫ 𝟙 _ = _
  have h : (unitSectionEquiv W (unit W) U).symm (1 : Γ(W, U)) = 𝟙 _ := by
    apply (unitSectionEquiv W (unit W) U).symm_apply_eq.mpr
    rfl
  rw [h, Category.id_comp, Category.comp_id]

theorem dual_coordinate (s : L ⟶ unit W) :
    (overHomFrameIso W L (unit W) e).hom.val.app (op (Over.mk (𝟙 U))) (s.over U) =
      inverseChartRatio e s := by
  change unitSectionEquiv W (unit W) U (restrict W (unit W) L le_rfl e.inv ≫ s.over U) = _
  rw [restrict_self]
  rfl


end GradedSections
end WP.NefFoundations
