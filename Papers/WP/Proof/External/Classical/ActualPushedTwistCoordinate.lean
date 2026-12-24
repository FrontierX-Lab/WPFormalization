import Papers.WP.Proof.External.Classical.ActualPushforwardScalarSection

/-! Push a section of the inverse line onto its integral support and
identify the first arrow of the resulting twisted exact sequence. -/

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


variable (t : T ⟶ W)

theorem pushed_scalar_iso (hf : HasUnitFrames F) :
    ∃ e : directUnit t ≅ homSheaf W F
      ((Scheme.Modules.pushforward t).obj ((Scheme.Modules.pullback t).obj F)),
      e.hom ≫ projectionMap t F ((Scheme.Modules.pullback t).obj F) =
        (Scheme.Modules.pushforward t).map
          (actualRankOneScalarEnd ((Scheme.Modules.pullback t).obj F)) := by
  let A := (Scheme.Modules.pullback t).obj F
  obtain ⟨O, ho, _, ⟨u⟩⟩ := (hf.pullback t).affine_cover
  let d := (actualRankOneEndomorphismUnitIso A O ho u).symm
  let _ := projectionMap_isIso t A hf
  let a := asIso (projectionMap t F A)
  let b := (Scheme.Modules.pushforward t).mapIso d
  refine ⟨b ≪≫ a.symm, ?_⟩
  change (b.hom ≫ a.inv) ≫ a.hom = b.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option maxRecDepth 4000 in
-- Compare the scalar action on the pushforward with the pulled coordinate.
theorem pushed_twist_arrow (hp : HasUnitFrames P) (s : lineDual P ⟶ unit W) :
    ∃ e : directUnit t ≅ (lineStep P).obj
      ((Scheme.Modules.pushforward t).obj ((Scheme.Modules.pullback t).obj (lineDual P))),
      e.hom ≫ (lineStep P).map ((Scheme.Modules.pushforward t).map (pullInverseSection t s)) =
        mulSection s (directUnit t) := by
  obtain ⟨e, he⟩ := pushed_scalar_iso t hp.dual
  refine ⟨e, ?_⟩
  apply framed_local_ext hp
  intro U d z
  rw [schemeHom_comp_apply]
  apply (frameCoefficientEquiv W (lineDual P) (directUnit t) d le_rfl).injective
  rw [mulSection_scalar]
  refine (frame_projection_value t d s z (Scheme.Modules.Hom.app e.hom U z) ?_).trans ?_
  · exact congrArg (fun a => Scheme.Modules.Hom.app a U z) he
  · change inverseChartRatio d s • z =
      (show Γ(W, U) from unitSectionEquiv W (unit W) U
        (restrict W _ _ le_rfl d.inv ≫ s.over U)) • z
    rw [restrict_self]
    rfl

end GradedSections
end WP.NefFoundations
