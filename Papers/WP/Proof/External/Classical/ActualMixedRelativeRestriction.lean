import Papers.WP.Proof.External.Classical.ActualMixedIntegralRestriction

/-! Restriction from an intermediate closed subscheme is onto once
restriction from the ambient scheme is onto. -/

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


variable {R : Scheme.{0}} (t : T ⟶ W) (i : R ⟶ T)

local notation "res" => WP.Geometry.SectionConormal.evaluation

theorem restriction_factor :
    res t ≫ (Scheme.Modules.pushforward t).map (res i) ≫
      ((Scheme.Modules.pushforwardComp i t).app (unit R)).hom = res (i ≫ t) := by
  apply schemeHom_ext_apply
  intro V z
  exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_app i t V) z).symm

theorem relative_onto (q : W ⟶ Spec (CommRingCat.of K)) (B : W.Modules ⥤ W.Modules)
    (h : Function.Surjective (nativeMap q (B.map (res (i ≫ t))) 0)) :
    Function.Surjective
      (nativeMap q (B.map ((Scheme.Modules.pushforward t).map (res i))) 0) := by
  let e := B.mapIso ((Scheme.Modules.pushforwardComp i t).app (unit R))
  intro z
  obtain ⟨w, hw⟩ := h (globalIso q e z)
  refine ⟨nativeMap q (B.map (res t)) 0 w, (globalIso q e).injective ?_⟩
  let g := B.map ((Scheme.Modules.pushforward t).map (res i))
  change nativeMap q e.hom 0 (nativeMap q g 0 (nativeMap q (B.map (res t)) 0 w)) = _
  refine Eq.trans ?_ hw
  rw [← global_comp q (B.map (res t)) g]
  refine (global_comp q (B.map (res t) ≫ g) e.hom w).symm.trans ?_
  have he : (B.map (res t) ≫ g) ≫ e.hom = B.map (res (i ≫ t)) := by
    rw [← restriction_factor t i, B.map_comp, B.map_comp, Category.assoc]
    rfl
  exact congrArg (fun f => nativeMap q f 0 w) he

theorem rank_difference_of_onto (hp : HasUnitFrames P) (f : H ⟶ F) (g : F ⟶ G)
    (z : f ≫ g = 0) (hs : (ShortComplex.mk f g z).ShortExact) (n : ℕ)
    (hf : FiniteSection q P n F)
    (ho : Function.Surjective (nativeMap q ((powerStep P n).map g) 0)) :
    hilbert q P G n = hilbert q P F n - hilbert q P H n := by
  obtain ⟨O, he, _, ⟨u⟩⟩ := hp.affine_cover
  let S := ShortComplex.mk f g z
  let A := S.map (powerStep P n)
  have hm := global_rank_step q A (powerStep_shortExact P O he u n S hs) hf
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective (nativeMap q A.g 0) from ho),
    finrank_top] at hm
  have hh : hilbert q P F n = hilbert q P H n + hilbert q P G n :=
    (congrArg (Nat.cast : ℕ → ℝ) hm).trans (Nat.cast_add _ _)
  rw [hh, add_sub_cancel_left]

end GradedSections
end WP.NefFoundations
