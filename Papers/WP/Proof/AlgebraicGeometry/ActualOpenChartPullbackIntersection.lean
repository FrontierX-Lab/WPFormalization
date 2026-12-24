import Papers.WP.Proof.AlgebraicGeometry.ActualModuleOpenPullbackMapPaths

/-! Transport an actual affine-chart overlap equation to the original
open intersection on which the line comparisons glue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem actualPullbackPathMapCongr_refl {X U : Scheme.{0}} {M N : X.Modules}
    (u : U ⟶ X) (a : (Scheme.Modules.pullback u).obj M ⟶ (Scheme.Modules.pullback u).obj N) :
    actualPullbackPathMapCongr (rfl : u = u) a = a := by
  change (𝟙 _) ≫ a ≫ 𝟙 _ = a
  simp only [Category.id_comp, Category.comp_id]

private theorem actualPullbackPathMap_injective_of_iso {X U Z : Scheme.{0}} {M N : X.Modules}
    (e : Z ≅ U) (u : U ⟶ X) :
    Function.Injective (actualPullbackPathMap (M := M) (N := N) e.hom u) := by
  intro a b h
  have hMap : (Scheme.Modules.pullback e.hom).map a = (Scheme.Modules.pullback e.hom).map b := by
    apply (cancel_epi ((Scheme.Modules.pullbackComp e.hom u).inv.app M)).1
    apply (cancel_mono ((Scheme.Modules.pullbackComp e.hom u).hom.app N)).1
    simpa only [actualPullbackPathMap, Category.assoc] using h
  let P := Scheme.Modules.pullback e.hom
  let Q := Scheme.Modules.pullback e.inv
  let A := (Scheme.Modules.pullback u).obj M
  let B := (Scheme.Modules.pullback u).obj N
  let I := Scheme.Modules.pullbackComp e.inv e.hom ≪≫ Scheme.Modules.pullbackCongr e.inv_hom_id ≪≫
    Scheme.Modules.pullbackId U
  apply (cancel_epi (I.hom.app A)).1
  have ha := I.hom.naturality a
  have hb := I.hom.naturality b
  change Q.map (P.map a) ≫ I.hom.app B = I.hom.app A ≫ a at ha
  change Q.map (P.map b) ≫ I.hom.app B = I.hom.app A ≫ b at hb
  rw [← ha, ← hb, hMap]

/-- Transport a given actual chart isomorphism to the literal open
subscheme which is the image of the chart. -/
def actualOpenChartPullbackIso {X Z : Scheme.{0}} {M N : X.Modules}
    (u : Z ⟶ X) [IsOpenImmersion u]
    (a : (Scheme.Modules.pullback u).obj M ≅ (Scheme.Modules.pullback u).obj N) :
    (Scheme.Modules.pullback u.opensRange.ι).obj M ≅
      (Scheme.Modules.pullback u.opensRange.ι).obj N :=
  actualPullbackPathIsoCongr (Scheme.Hom.isoOpensRange_inv_comp u)
    (actualPullbackPathIso u.isoOpensRange.inv u a)

/-- The actual morphism on the open image determines the supplied
original affine-chart isomorphism. -/
theorem actualOpenChartPullbackIso_hom_injective {X Z : Scheme.{0}} {M N : X.Modules}
    (u : Z ⟶ X) [IsOpenImmersion u]
    {a b : (Scheme.Modules.pullback u).obj M ≅ (Scheme.Modules.pullback u).obj N}
    (h : (actualOpenChartPullbackIso u a).hom = (actualOpenChartPullbackIso u b).hom) :
    a.hom = b.hom := by
  apply actualPullbackPathMap_injective_of_iso u.isoOpensRange.symm u
  apply actualPullbackPathMapCongr_injective (Scheme.Hom.isoOpensRange_inv_comp u)
  exact h

/-- Transporting a globally defined isomorphism from an actual chart
to its open image gives the original open pullback of that isomorphism. -/
theorem actualOpenChartPullbackIso_map {X Z : Scheme.{0}} {M N : X.Modules}
    (u : Z ⟶ X) [IsOpenImmersion u] (a : M ≅ N) :
    actualOpenChartPullbackIso u ((Scheme.Modules.pullback u).mapIso a) =
      (Scheme.Modules.pullback u.opensRange.ι).mapIso a := by
  let d := u.isoOpensRange.inv
  let E := Scheme.Modules.pullbackComp d u ≪≫
    Scheme.Modules.pullbackCongr (Scheme.Hom.isoOpensRange_inv_comp u)
  apply Iso.ext
  have h := E.hom.naturality a.hom
  change E.inv.app M ≫ ((Scheme.Modules.pullback u) ⋙ (Scheme.Modules.pullback d)).map a.hom ≫
    E.hom.app N = _
  rw [h, Iso.inv_hom_id_app_assoc]
  rfl


set_option maxRecDepth 2400 in
set_option maxHeartbeats 2200000 in
-- The stock pullback paths paste through the original inverse chart and the intersection inclusions.
private theorem actualPullbackPathMap_refine_via_open {X Z U W V : Scheme.{0}}
    {M N : X.Modules} (u : Z ⟶ X) (i₀ : U ⟶ Z) (j : W ⟶ U) (e : V ⟶ W)
    {r : U ⟶ X} (h₀ : i₀ ≫ u = r) {v : W ⟶ X} (h₁ : j ≫ r = v)
    {l : V ⟶ Z} (h₂ : l = e ≫ j ≫ i₀) (h : l ≫ u = e ≫ v)
    (a : (Scheme.Modules.pullback u).obj M ⟶ (Scheme.Modules.pullback u).obj N) :
    actualPullbackPathMap e v (actualPullbackPathMapCongr h₁
      (actualPullbackPathMap j r (actualPullbackPathMapCongr h₀ (actualPullbackPathMap i₀ u a)))) =
    actualPullbackPathMapCongr h (actualPullbackPathMap l u a) := by
  subst r
  subst v
  subst l
  rw [actualPullbackPathMapCongr_refl, actualPullbackPathMapCongr_refl,
    actualPullbackPathMap_comp, actualPullbackPathMap_comp]
  exact actualPullbackPathMap_congr_left (Category.assoc e j i₀).symm u a

variable {X Z S L : Scheme.{0}} {M N : X.Modules}
  (u : Z ⟶ X) (v : S ⟶ X) [IsOpenImmersion u] [IsOpenImmersion v]
  (l : L ⟶ Z) (k : L ⟶ S) [IsOpenImmersion l]

set_option maxRecDepth 2600 in
set_option maxHeartbeats 3150000 in
-- Identify the actual overlap with its original open intersection before comparing the two normalized maps.
/-- Agreement on a genuine chart overlap transfers to the actual
intersection of the original two open images. -/
theorem actualOpenChartPullbackIso_intersection
    (h : k ≫ v = l ≫ u)
    (hImage : Set.range (l ≫ u) = ((u.opensRange ⊓ v.opensRange : X.Opens) : Set X))
    (a : (Scheme.Modules.pullback u).obj M ≅ (Scheme.Modules.pullback u).obj N)
    (b : (Scheme.Modules.pullback v).obj M ≅ (Scheme.Modules.pullback v).obj N)
    (hb : (inverseImagePathIso u l v k h).hom.app M ≫
      (Scheme.Modules.pullback l).map a.hom =
      (Scheme.Modules.pullback k).map b.hom ≫ (inverseImagePathIso u l v k h).hom.app N) :
    let W := u.opensRange ⊓ v.opensRange
    let j₁ : W ≤ u.opensRange := inf_le_left
    let j₂ : W ≤ v.opensRange := inf_le_right
    actualPullbackPathMapCongr (Scheme.homOfLE_ι X j₁)
      (actualPullbackPathMap (X.homOfLE j₁) u.opensRange.ι (actualOpenChartPullbackIso u a).hom) =
    actualPullbackPathMapCongr (Scheme.homOfLE_ι X j₂)
      (actualPullbackPathMap (X.homOfLE j₂) v.opensRange.ι (actualOpenChartPullbackIso v b).hom) := by
  let W := u.opensRange ⊓ v.opensRange
  let j₁ : W ≤ u.opensRange := inf_le_left
  let j₂ : W ≤ v.opensRange := inf_le_right
  let d₁ := X.homOfLE j₁
  let d₂ := X.homOfLE j₂
  have hr : Set.range (l ≫ u) = Set.range W.ι := hImage.trans W.range_ι.symm
  let e := IsOpenImmersion.isoOfRangeEq (l ≫ u) W.ι hr
  have he : e.hom ≫ W.ι = l ≫ u :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have h₀ : l = e.hom ≫ d₁ ≫ u.isoOpensRange.inv := by
    apply (cancel_mono u).1
    rw [Category.assoc, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, Scheme.homOfLE_ι, he]
  have h₁ : k = e.hom ≫ d₂ ≫ v.isoOpensRange.inv := by
    apply (cancel_mono v).1
    rw [Category.assoc, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp, Scheme.homOfLE_ι, he, h]
  apply actualPullbackPathMap_injective_of_iso e W.ι
  change actualPullbackPathMap e.hom W.ι (actualPullbackPathMapCongr (Scheme.homOfLE_ι X j₁)
    (actualPullbackPathMap d₁ u.opensRange.ι (actualPullbackPathMapCongr
      (Scheme.Hom.isoOpensRange_inv_comp u) (actualPullbackPathMap u.isoOpensRange.inv u a.hom)))) =
    actualPullbackPathMap e.hom W.ι (actualPullbackPathMapCongr (Scheme.homOfLE_ι X j₂)
      (actualPullbackPathMap d₂ v.opensRange.ι (actualPullbackPathMapCongr
        (Scheme.Hom.isoOpensRange_inv_comp v) (actualPullbackPathMap v.isoOpensRange.inv v b.hom))))
  rw [actualPullbackPathMap_refine_via_open u u.isoOpensRange.inv d₁ e.hom
      (Scheme.Hom.isoOpensRange_inv_comp u) (Scheme.homOfLE_ι X j₁) h₀ he.symm a.hom,
    actualPullbackPathMap_refine_via_open v v.isoOpensRange.inv d₂ e.hom
      (Scheme.Hom.isoOpensRange_inv_comp v) (Scheme.homOfLE_ι X j₂) h₁ (h.trans he.symm) b.hom]
  rw [actualPullbackPathMap_square l u k v h a.hom b.hom hb, actualPullbackPathMapCongr_trans]

end WP.AlgebraicGeometry.MarkedCurves
