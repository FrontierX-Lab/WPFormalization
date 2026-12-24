import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasCommonOpenAffineImage
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasTensorRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalCommonOpenAffineDetection

/-! The whole integral affine chart reads the actual canonical
common-open comparison in the original coefficient tensor modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X Y S : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [S.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of K)} (f : Y ⟶ X) (i : S ⟶ Y)
  [IsOpenImmersion i] [IsOpenImmersion (i ≫ f)]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame (f ≫ p) y)
  (H : ∀ s : S, ActualRelativeCanonicalModuleFrame (i ≫ f ≫ p) s)
  (x : X) (y : Y) {T : Type} [CommRing T] [Algebra K T]
  (k : Spec (CommRingCat.of T) ⟶ S) [IsOpenImmersion k] [IsIntegral (Spec (CommRingCat.of T))]
  [Algebra (F x).ring T] [Algebra (G y).ring T]
  [Algebra.Etale (F x).ring T] [Algebra.Etale (G y).ring T]

private abbrev A := (F x).ring
private abbrev B := (G y).ring
private abbrev a := CommRingCat.ofHom (algebraMap (A F x) T)
private abbrev b := CommRingCat.ofHom (algebraMap (B f G y) T)
private abbrev E₁ := actualCanonicalModuleAtlasLine_openImmersionIso (i ≫ f) (Category.assoc i f p) F H
private abbrev E₂ := actualCanonicalModuleAtlasLine_openImmersionIso i (rfl : i ≫ (f ≫ p) = _) G H

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4400000 in
-- Refine by the genuine common frame intersecting the given affine chart and descend the actual maps.
/-- On an integral affine chart of the genuine common open, the
actual whole canonical comparison is the original tensor comparison. -/
theorem actualCanonicalAtlas_commonOpenAffineComparison_on_integralAffine
    (hRange : f ⁻¹ᵁ (i ≫ f).opensRange ≤ i.opensRange)
    (z : Spec (CommRingCat.of T))
    (hGroundA : let := (F x).ground; IsScalarTower K (A F x) T)
    (hGroundB : let := (G y).ground; IsScalarTower K (B f G y) T)
    (hA : k ≫ i ≫ f = Spec.map (a F x (T := T)) ≫ (F x).toOriginal)
    (hB : k ≫ i = Spec.map (b f G y (T := T)) ≫ (G y).toOriginal) :
    let := (F x).ground
    let := (G y).ground
    let := hGroundA
    let := hGroundB
    let R₁ := (Scheme.Modules.pullbackCongr hA).app (actualCanonicalModuleAtlasLine F) ≪≫
      actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := T) (a F x (T := T)) rfl
    let R₂ := (Scheme.Modules.pullbackCongr hB).app (actualCanonicalModuleAtlasLine G) ≪≫
      actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := T) (b f G y (T := T)) rfl
    R₁.inv ≫ (actualCommonOpenAffineComparison f i k (E₁ f i F H) (E₂ f i G H)).hom ≫ R₂.hom =
      (tilde.functor (CommRingCat.of T)).map
        (((F x).line.extensionCompare (T := T) (G y).line).val.toModuleIso.hom) := by
  let := (F x).ground
  let := (G y).ground
  let := hGroundA
  let := hGroundB
  let MF := actualCanonicalModuleAtlasLine F
  let MG := actualCanonicalModuleAtlasLine G
  let a₀ := a F x (T := T)
  let b₀ := b f G y (T := T)
  let u := (F x).toOriginal
  let v := (G y).toOriginal
  let L := (F x).line
  let M := (G y).line
  let R₁ := (Scheme.Modules.pullbackCongr hA).app MF ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := T) a₀ rfl
  let R₂ := (Scheme.Modules.pullbackCongr hB).app MG ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := T) b₀ rfl
  let s := k z
  let W := (H s).originalOpen ⊓ k.opensRange
  obtain ⟨hW, hz⟩ := actualCommonOpen_affineRefinement_open k (H s).originalOpen_isAffine z
    (H s).originalOpen_mem
  let hChart : W ≤ k.opensRange := inf_le_right
  let U := Γ(S, W)
  let D := A F x
  let E := B f G y
  let l₀ := actualCommonOpen_affineRefinement_map k hW hChart
  let : Algebra T U := actualAffineMapAlgebra l₀
  let r := CommRingCat.ofHom (algebraMap T U)
  let l := Spec.map r
  have hl₀ : l = l₀ := actualAffineMapAlgebra_SpecMap l₀
  have hlk : l ≫ k = hW.fromSpec :=
    (congrArg (fun a ↦ a ≫ k) hl₀).trans (actualCommonOpen_affineRefinement_map_comp k hW hChart)
  let : IsOpenImmersion l := hl₀.symm ▸ inferInstanceAs (IsOpenImmersion l₀)
  let : IsDominant l := hl₀.symm ▸ actualCommonOpen_affineRefinement_map_isDominant k hW hChart s hz
  let : IsSchemeTheoreticallyDominant l := IsSchemeTheoreticallyDominant.of_isDominant l
  let : Algebra K U := ((algebraMap T U).comp (algebraMap K T)).toAlgebra
  let : Algebra D U := ((algebraMap T U).comp (algebraMap D T)).toAlgebra
  let : Algebra E U := ((algebraMap T U).comp (algebraMap E T)).toAlgebra
  let : IsScalarTower K T U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower D T U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower E T U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower K D U := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply K T U, IsScalarTower.algebraMap_apply K D T,
      ← IsScalarTower.algebraMap_apply D T U]
  let : IsScalarTower K E U := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply K T U, IsScalarTower.algebraMap_apply K E T,
      ← IsScalarTower.algebraMap_apply E T U]
  have hEtale : RingHom.Etale r.hom :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := r)).mp (inferInstanceAs (Etale l))
  let : Algebra.Etale T U := hEtale
  let : Algebra.Etale D U := Algebra.Etale.comp D T U
  let : Algebra.Etale E U := Algebra.Etale.comp E T U
  have hF : W ≤ (i ≫ f) ⁻¹ᵁ (F x).originalOpen := by
    rintro w ⟨_, t, ht⟩
    subst w
    exact ⟨Spec.map a₀ t, (congrArg (fun j : Spec (CommRingCat.of T) ⟶ X ↦ j t) hA).symm⟩
  have hG : W ≤ i ⁻¹ᵁ (G y).originalOpen := by
    rintro w ⟨_, t, ht⟩
    subst w
    exact ⟨Spec.map b₀ t, (congrArg (fun j : Spec (CommRingCat.of T) ⟶ Y ↦ j t) hB).symm⟩
  let hAr : (l ≫ k) ≫ i ≫ f = Spec.map (a₀ ≫ r) ≫ u := by
    rw [Category.assoc, hA, Spec.map_comp, Category.assoc]
  let hBr : (l ≫ k) ≫ i = Spec.map (b₀ ≫ r) ≫ v := by
    rw [Category.assoc, hB, Spec.map_comp, Category.assoc]
  let ha : (a₀ ≫ r).hom = algebraMap D U := (IsScalarTower.algebraMap_eq D T U).symm
  let hb : (b₀ ≫ r).hom = algebraMap E U := (IsScalarTower.algebraMap_eq E T U).symm
  let S₁ := (Scheme.Modules.pullbackCongr hAr).app MF ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := U) (a₀ ≫ r) ha
  let S₂ := (Scheme.Modules.pullbackCongr hBr).app MG ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := U) (b₀ ≫ r) hb
  let P₁ := actualAffineTensorRefinementIso (T := T) (U := U) L.coefficientModule
  let P₂ := actualAffineTensorRefinementIso (T := T) (U := U) M.coefficientModule
  have hRef (m : Spec U ⟶ S) (hm : m = hW.fromSpec)
      (hα : m ≫ i ≫ f = Spec.map (a₀ ≫ r) ≫ u) (hβ : m ≫ i = Spec.map (b₀ ≫ r) ≫ v) :
      let C₁ := (Scheme.Modules.pullbackCongr hα).app MF ≪≫
        actualCanonicalModuleAtlasLine_affineFrameTensorIso F x (T := U) (a₀ ≫ r) ha
      let C₂ := (Scheme.Modules.pullbackCongr hβ).app MG ≪≫
        actualCanonicalModuleAtlasLine_affineFrameTensorIso G y (T := U) (b₀ ≫ r) hb
      C₁.inv ≫ (actualCommonOpenAffineComparison f i m (E₁ f i F H) (E₂ f i G H)).hom ≫ C₂.hom =
        (tilde.functor U).map ((L.extensionCompare (T := U) M).val.toModuleIso.hom) := by
    subst m
    exact actualCanonicalAtlas_commonOpenAffineComparison_on_affineImage f i F G H x y hW
      hRange hF hG s inf_le_left (inferInstanceAs (IsScalarTower K D U))
      (inferInstanceAs (IsScalarTower K E U)) (a₀ ≫ r) (b₀ ≫ r) ha hb hα hβ
  have hR₁ : ((Scheme.Modules.pullbackComp l (k ≫ i ≫ f)).app MF).symm ≪≫
      (Scheme.Modules.pullback l).mapIso R₁ ≪≫ P₁ = S₁ :=
    actualCanonicalModuleAtlasLine_affineFrameTensorIso_refine (T := T) (U := U) F x (k ≫ i ≫ f) hA
  have hR₂ : ((Scheme.Modules.pullbackComp l (k ≫ i)).app MG).symm ≪≫
      (Scheme.Modules.pullback l).mapIso R₂ ≪≫ P₂ = S₂ :=
    actualCanonicalModuleAtlasLine_affineFrameTensorIso_refine (T := T) (U := U) G y (k ≫ i) hB
  let p := (tildeSelf (R := CommRingCat.of T)).symm ≪≫
    (tilde.functor (CommRingCat.of T)).mapIso (extensionFrame (T := T) (F x).frame).toModuleIso
  let q := (tildeSelf (R := CommRingCat.of T)).symm ≪≫
    (tilde.functor (CommRingCat.of T)).mapIso (extensionFrame (T := T) (G y).frame).toModuleIso
  exact actualCommonOpenAffineComparison_detects_denseRefinement f i k l (E₁ f i F H) (E₂ f i G H)
    p q R₁ R₂ S₁ S₂ P₁ P₂ hR₁ hR₂ _ _ (actualAffineCanonicalComparison_refine L M (G y).frame)
    (hRef (l ≫ k) hlk hAr hBr)

end WP.AlgebraicGeometry.MarkedCurves
