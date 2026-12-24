import Papers.WP.Proof.External.Classical.ActualAffineLineSectionProjectivity

/-! Affine-open surjectivity survives every tensor step by an invertible module. -/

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


theorem affine_twist_onto (hp : HasUnitFrames P) (hu : IsAffineOpen U)
    (g : F ⟶ G) (h : Function.Surjective (Scheme.Modules.Hom.app g U)) :
    Function.Surjective (Scheme.Modules.Hom.app (twistMap P g) U) := by
  let _ := hp.quasicoherent
  let _ := affine_line_projective hp hu
  let E := actualAffineHomSectionEquiv P F hu
  let D := actualAffineHomSectionEquiv P G hu
  intro z
  let f : Γ(F, U) →ₗ[Γ(W, U)] Γ(G, U) := (g.val.app (op U)).hom
  obtain ⟨u, hu⟩ := Module.projective_lifting_property f (D z) h
  obtain ⟨x, rfl⟩ := E.surjective u
  exact ⟨x, D.injective hu⟩

theorem affine_power_onto (hp : HasUnitFrames P) (hu : IsAffineOpen U)
    (g : F ⟶ G) (h : Function.Surjective (Scheme.Modules.Hom.app g U)) (n : ℕ) :
    Function.Surjective (Scheme.Modules.Hom.app ((powerStep P n).map g) U) := by
  induction n generalizing F G with
  | zero => exact h
  | succ n ih => exact ih (twistMap (lineDual P) g) (affine_twist_onto hp.dual hu g h)

theorem affine_grid_onto {L M : W.Modules} (hl : HasUnitFrames L) (hm : HasUnitFrames M)
    (hu : IsAffineOpen U) (t : T ⟶ W) [IsClosedImmersion t] (b c : ℕ) :
    Function.Surjective (Scheme.Modules.Hom.app ((grid L M b c).map
      (WP.Geometry.SectionConormal.evaluation t)) U) :=
  affine_power_onto hl hu _ (affine_power_onto hm hu (WP.Geometry.SectionConormal.evaluation t)
    (t.app_surjective U hu) c) b

end GradedSections
end WP.NefFoundations
