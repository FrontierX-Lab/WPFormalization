import Papers.WP.Proof.External.Classical.ActualTwistCoordinateValue

/-! Commutation of two section multiplications on the actual sheaves,
and its transport through arbitrary powers. -/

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


theorem framed_local_ext (hp : HasUnitFrames P) (f g : F ⟶ G)
    (h : ∀ (U : W.Opens), ((lineDual P).over U ≅ (unit W).over U) →
      ∀ z : Γ(F, U), f.app U z = g.app U z) : f = g := by
  let D := (SheafOfModules.toSheaf W.ringCatSheaf).obj G
  apply schemeHom_ext_apply
  intro V z
  apply TopCat.Presheaf.IsSheaf.section_ext D.property (U := op V)
  intro x hx
  obtain ⟨U, hu, ⟨e⟩⟩ := hp.dual x
  let a := actualOpenFrame_restrict (show V ⊓ U ≤ U from inf_le_right) e
  let k := (homOfLE (show V ⊓ U ≤ V from inf_le_left)).op
  refine ⟨V ⊓ U, inf_le_left, ⟨hx, hu⟩, ?_⟩
  refine (PresheafOfModules.naturality_apply f.val k z).symm.trans ?_
  refine Eq.trans ?_ (PresheafOfModules.naturality_apply g.val k z)
  exact h (V ⊓ U) a (F.val.map k z)

theorem mulSection_comm (hp : HasUnitFrames P) (p s : lineDual P ⟶ unit W) (F : W.Modules) :
    mulSection p F ≫ (lineStep P).map (mulSection s F) =
      mulSection s F ≫ (lineStep P).map (mulSection p F) := by
  rw [← mulSection_natural p, ← mulSection_natural s]
  apply framed_local_ext hp
  intro U e z
  rw [schemeHom_comp_apply, schemeHom_comp_apply]
  exact mulSection_on_frame s p F e z

theorem tower_comm (hp : HasUnitFrames P) (p s : lineDual P ⟶ unit W)
    (F : W.Modules) (n : ℕ) :
    (powerStep P n).map (mulSection p F) ≫ (powerStep P (n + 1)).map (mulSection s F) =
      (powerStep P n).map (mulSection s F) ≫ (powerStep P (n + 1)).map (mulSection p F) := by
  let B := powerStep P n
  change B.map (mulSection p F) ≫ B.map ((lineStep P).map (mulSection s F)) =
    B.map (mulSection s F) ≫ B.map ((lineStep P).map (mulSection p F))
  rw [← B.map_comp, ← B.map_comp, mulSection_comm hp]

end GradedSections
end WP.NefFoundations
