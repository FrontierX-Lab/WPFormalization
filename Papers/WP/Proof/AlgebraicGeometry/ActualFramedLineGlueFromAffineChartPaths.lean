import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineGlueFromOpenPullbacks
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenChartPullbackIntersection

/-! Actual affine chart comparisons glue when their original overlap
paths agree with the single dense open comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsReduced X] [IsNoetherian X] {M N : X.Modules}
  {ι : Type} (U : ι → Scheme.{0}) (u : ∀ j, U j ⟶ X) [∀ j, IsOpenImmersion (u j)]
  {S : Scheme.{0}} (v : S ⟶ X) [IsOpenImmersion v]

private def actualOpenChartPullbackFrame {Z : Scheme.{0}} {P : X.Modules}
    (f : Z ⟶ X) [IsOpenImmersion f]
    (a : SheafOfModules.unit Z.ringCatSheaf ≅ (Scheme.Modules.pullback f).obj P) :
    SheafOfModules.unit f.opensRange.toScheme.ringCatSheaf ≅
      (Scheme.Modules.pullback f.opensRange.ι).obj P :=
  let k := f.isoOpensRange.inv
  (unitPullbackIso k).symm ≪≫ (Scheme.Modules.pullback k).mapIso a ≪≫
    (Scheme.Modules.pullbackComp k f).app P ≪≫
      (Scheme.Modules.pullbackCongr (Scheme.Hom.isoOpensRange_inv_comp f)).app P

private theorem actualOpenInclusionPullbackPath_map {X : Scheme.{0}} {M N : X.Modules}
    {U V : X.Opens} (h : V ≤ U)
    (a : (Scheme.Modules.pullback U.ι).obj M ⟶ (Scheme.Modules.pullback U.ι).obj N) :
    (actualOpenInclusionPullbackPath h).hom.app M ≫
        (Scheme.Modules.pullback (X.homOfLE h)).map a ≫ (actualOpenInclusionPullbackPath h).inv.app N =
      actualPullbackPathMapCongr (Scheme.homOfLE_ι X h)
        (actualPullbackPathMap (X.homOfLE h) U.ι a) := by
  let d := X.homOfLE h
  let E := Scheme.Modules.pullbackComp d U.ι
  let c := Scheme.homOfLE_ι X h
  let C := Scheme.Modules.pullbackCongr c
  have hc : (Scheme.Modules.pullbackCongr c.symm) = C.symm := by
    have aux {x y : V.toScheme ⟶ X} (h : x = y) :
        (Scheme.Modules.pullbackCongr h.symm) = (Scheme.Modules.pullbackCongr h).symm := by
      subst y
      rfl
    exact aux c
  change ((Scheme.Modules.pullbackCongr c.symm) ≪≫ E.symm).hom.app M ≫
      (Scheme.Modules.pullback d).map a ≫ ((Scheme.Modules.pullbackCongr c.symm) ≪≫ E.symm).inv.app N = _
  rw [hc]
  simp only [actualPullbackPathMapCongr, actualPullbackPathMap, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, NatTrans.comp_app, Category.assoc] <;> rfl

set_option maxRecDepth 2550 in
set_option maxHeartbeats 3300000 in
-- Transport each actual chart overlap to the literal intersection and apply actual dense gluing.
/-- True affine chart maps glue along their actual overlaps with a
single dense open comparison. The result recovers each original
chart on its literal open image. -/
theorem actualFramedLineIso_glue_of_denseAffineChartPaths
    (hDense : Dense (v.opensRange : Set X)) (hU : iSup (fun j ↦ (u j).opensRange) = ⊤)
    (a : ∀ j, SheafOfModules.unit (U j).ringCatSheaf ≅ (Scheme.Modules.pullback (u j)).obj M)
    (b : ∀ j, SheafOfModules.unit (U j).ringCatSheaf ≅ (Scheme.Modules.pullback (u j)).obj N)
    (s : ∀ j, (Scheme.Modules.pullback (u j)).obj M ≅ (Scheme.Modules.pullback (u j)).obj N)
    (t : (Scheme.Modules.pullback v).obj M ≅ (Scheme.Modules.pullback v).obj N)
    (L : ι → Scheme.{0}) (l : ∀ j, L j ⟶ U j) [∀ j, IsOpenImmersion (l j)]
    (k : ∀ j, L j ⟶ S) (h : ∀ j, k j ≫ v = l j ≫ u j)
    (hImage : ∀ j, Set.range (l j ≫ u j) =
      (((u j).opensRange ⊓ v.opensRange : X.Opens) : Set X))
    (hAgree : ∀ j, (inverseImagePathIso (u j) (l j) v (k j) (h j)).hom.app M ≫
        (Scheme.Modules.pullback (l j)).map (s j).hom =
      (Scheme.Modules.pullback (k j)).map t.hom ≫ (inverseImagePathIso (u j) (l j) v (k j) (h j)).hom.app N) :
    ∃ ψ : M ≅ N, (∀ j, (Scheme.Modules.pullback (u j)).map ψ.hom = (s j).hom) ∧
      (Scheme.Modules.pullback v).map ψ.hom = t.hom := by
  let U₀ := fun j ↦ (u j).opensRange
  let V₀ := v.opensRange
  let s₀ := fun j ↦ actualOpenChartPullbackIso (u j) (s j)
  let t₀ := actualOpenChartPullbackIso v t
  have hAgree₀ (j : ι) :
      let j₁ : U₀ j ⊓ V₀ ≤ U₀ j := inf_le_left
      let j₂ : U₀ j ⊓ V₀ ≤ V₀ := inf_le_right
      let C₁ := actualOpenInclusionPullbackPath j₁
      let C₂ := actualOpenInclusionPullbackPath j₂
      C₁.hom.app M ≫ (Scheme.Modules.pullback (X.homOfLE j₁)).map (s₀ j).hom ≫ C₁.inv.app N =
        C₂.hom.app M ≫ (Scheme.Modules.pullback (X.homOfLE j₂)).map t₀.hom ≫ C₂.inv.app N := by
    intro j₁ j₂ C₁ C₂
    rw [actualOpenInclusionPullbackPath_map, actualOpenInclusionPullbackPath_map]
    exact actualOpenChartPullbackIso_intersection (u j) v (l j) (k j) (h j) (hImage j)
      (s j) t (hAgree j)
  obtain ⟨ψ, hψ, hθ⟩ := actualFramedLineIso_glue_of_denseOpenPullbacks M N U₀ V₀ hDense hU
    (fun j ↦ actualOpenChartPullbackFrame (u j) (a j))
    (fun j ↦ actualOpenChartPullbackFrame (u j) (b j)) s₀ t₀ hAgree₀
  refine ⟨ψ, ?_, ?_⟩
  · intro j
    have he := hψ j
    rw [actualHomSectionPullback_over] at he
    have hχ : (actualOpenChartPullbackIso (u j) ((Scheme.Modules.pullback (u j)).mapIso ψ)).hom =
        (actualOpenChartPullbackIso (u j) (s j)).hom := by
      rw [actualOpenChartPullbackIso_map]
      exact he
    exact actualOpenChartPullbackIso_hom_injective (u j) hχ
  · have hχ : (actualOpenChartPullbackIso v ((Scheme.Modules.pullback v).mapIso ψ)).hom =
        (actualOpenChartPullbackIso v t).hom := by
      rw [actualOpenChartPullbackIso_map]
      exact hθ
    exact actualOpenChartPullbackIso_hom_injective v hχ

end WP.AlgebraicGeometry.MarkedCurves
