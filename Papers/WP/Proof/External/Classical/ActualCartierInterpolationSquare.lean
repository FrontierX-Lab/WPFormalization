import Papers.WP.Proof.External.Classical.ActualCartierSectionEvaluation
import Papers.WP.Proof.External.Classical.ActualCartierMovedRestriction

/-! The multiplication and restriction square of a genuine Cartier pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.SectionConormal.Comparison

variable {T Y : Scheme.{0}} (b : Y ⟶ T) (L : T.Modules) {ι : Type}
    (O : ι → T.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))

local notation "G" => Scheme.Modules.pushforward b
local notation "P" => Scheme.Modules.pullback b
local notation "N" => lineStep L
local notation "ρ" => WP.Geometry.SectionConormal.evaluation b

include hO F in
/-- The moved member of the pencil provides all compatibility data.
No multiplication map or rank hypothesis on the curve is supplied. -/
theorem cartier_interpolation_square [IsIntegral Y] [IsNoetherian Y] [IsClosedImmersion b]
    {K : Type} [Field K] {q : T ⟶ Spec (CommRingCat.of K)} {Z : SurfacePointCut q}
    (yy : CartierPoint b L Z) :
    ∃ (p : cutModule b ⟶ pointSheaf Z)
      (f : unit T ⟶ (N).obj (unit T)) (g : cutModule b ⟶ (N).obj (cutModule b)),
      Mono g ∧ ρ ≫ p = WP.Geometry.SectionConormal.evaluation Z.i ∧
      ρ ≫ g = f ≫ (N).map ρ ∧ g ≫ (N).map p = 0 := by
  obtain ⟨D, v, u, w, hv, hu, H, hC, ev, eu, ⟨e⟩⟩ := yy
  have hk : u.ker = v.ker.comap b := by
    rw [← H.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_fst_of_isClosedImmersion v b
  let y := e.hom ≫ inclusion v
  let f := equationSection L y
  have hn : f ≫ (N).map ρ ≠ 0 := by
    rw [show f = equationSection L y from rfl, Ne, equationSection_zero]
    exact moved_nonzero b L O hO F v u w H.w hk ev eu e
  obtain ⟨p, hp⟩ := evaluation_factors b Z.i u hC
  obtain ⟨p', hp'⟩ := evaluation_factors v Z.i w (H.w.symm.trans hC)
  obtain ⟨g, hg, hs⟩ := moved_desc b L O hO F _ hn
  refine ⟨p, f, g, hg, hp, hs, ?_⟩
  let _ := closed_evaluation_epi b
  apply (cancel_epi ρ).mp
  rw [← Category.assoc, hs, Category.assoc, ← Functor.map_comp, hp, comp_zero]
  apply (equationSection_zero L y _).mpr
  rw [← hp']
  unfold y
  rw [Category.assoc, ← Category.assoc (inclusion v), inclusion_evaluation, zero_comp, comp_zero]

end WP.NefFoundations.NativeCuts
