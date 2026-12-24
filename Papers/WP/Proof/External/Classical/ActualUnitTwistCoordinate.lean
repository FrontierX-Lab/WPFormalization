import Papers.WP.Proof.External.Classical.ActualPositiveSectionChains

/-! Twisting the ideal sequence once turns its inclusion into multiplication
by the original section. The identification is the scalar endomorphism map. -/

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


theorem unit_twist_map (p : lineDual P ⟶ unit W) :
    actualRankOneScalarEnd (lineDual P) ≫ twistMap (lineDual P) p =
      mulSection p (unit W) := by
  apply (actualGlobalUnitSectionEquiv _).injective
  let U : W.Opens := ⊤
  let r : Γ(W, U) := 1
  have hr : (unitSectionEquiv W (unit W) U).symm r = 𝟙 _ := by
    apply (unitSectionEquiv W (unit W) U).injective
    rw [Equiv.apply_symm_apply]
    rfl
  change Scheme.Modules.Hom.app (twistMap (lineDual P) p) U
    ((1 : Γ(W, U)) • (𝟙 ((lineDual P).over U))) =
      Scheme.Modules.Hom.app (mulSection p (unit W)) U r
  rw [one_smul, twistMap_app, Category.id_comp, mulSection_apply, hr, Category.comp_id]

theorem precompose_short {D : W.Modules} (f : F ⟶ G) (g : G ⟶ H) (w : f ≫ g = 0)
    (h : (ShortComplex.mk f g w).ShortExact) (e : D ≅ F) {u : D ⟶ G}
    (he : e.hom ≫ f = u) : ∃ z : u ≫ g = 0, (ShortComplex.mk u g z).ShortExact := by
  have z : u ≫ g = 0 := by rw [← he, Category.assoc, w, comp_zero]
  let S := ShortComplex.mk f g w
  let R := ShortComplex.mk u g z
  let a : R ≅ S := ShortComplex.isoMk e (Iso.refl _) (Iso.refl _)
    (by change e.hom ≫ f = u ≫ 𝟙 _; rw [he, Category.comp_id]) (by simp [R, S])
  exact ⟨z, ShortComplex.shortExact_of_iso a.symm h⟩

theorem unit_twist_exact (hp : HasUnitFrames P) (p : lineDual P ⟶ unit W)
    (g : unit W ⟶ G) (w : p ≫ g = 0) (h : (ShortComplex.mk p g w).ShortExact) :
    ∃ z : mulSection p (unit W) ≫ (lineStep P).map g = 0,
      (ShortComplex.mk (mulSection p (unit W)) ((lineStep P).map g) z).ShortExact := by
  obtain ⟨O, ho, _, ⟨e⟩⟩ := hp.dual.affine_cover
  have he := twistMap_shortExact (lineDual P) O ho e (ShortComplex.mk p g w) h
  let a := (actualRankOneEndomorphismUnitIso (lineDual P) O ho e).symm
  exact precompose_short _ _ _ he a (unit_twist_map p)

end GradedSections
end WP.NefFoundations
