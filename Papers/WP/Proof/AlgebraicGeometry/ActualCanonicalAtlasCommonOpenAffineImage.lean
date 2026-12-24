import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasCommonOpenTensorComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalCommonOpenAffineRefinement

/-! On the actual affine source of a common open, the atlas
comparison reads directly in the original tensor coefficient modules. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X Y S : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated] [S.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of K)} (f : Y ⟶ X) (i : S ⟶ Y)
  [IsOpenImmersion i] [IsOpenImmersion (i ≫ f)]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame (f ≫ p) y)
  (H : ∀ s : S, ActualRelativeCanonicalModuleFrame (i ≫ f ≫ p) s)
  (x : X) (y : Y) {W : S.Opens} (hW : IsAffineOpen W)
  [Algebra K Γ(S, W)] [Algebra (F x).ring Γ(S, W)] [Algebra (G y).ring Γ(S, W)]
  [Algebra.Etale (F x).ring Γ(S, W)] [Algebra.Etale (G y).ring Γ(S, W)]

private abbrev h₁ : (i ≫ f) ≫ p = i ≫ f ≫ p := Category.assoc i f p
private abbrev h₂ : i ≫ (f ≫ p) = i ≫ f ≫ p := rfl

set_option maxRecDepth 2350 in
set_option maxHeartbeats 2950000 in
-- Use the two original affine image computations before applying actual sheaf map detection.
/-- On an affine common subopen contained in the genuine atlas
frames, the pulled-back canonical atlas comparison is the original
coefficient comparison on its literal section ring. -/
theorem actualCanonicalAtlas_commonOpenAffineComparison_on_affineImage
    (hRange : f ⁻¹ᵁ (i ≫ f).opensRange ≤ i.opensRange)
    (hF : W ≤ (i ≫ f) ⁻¹ᵁ (F x).originalOpen) (hG : W ≤ i ⁻¹ᵁ (G y).originalOpen)
    (s : S) (hH : W ≤ (H s).originalOpen)
    (hGroundA : let := (F x).ground; IsScalarTower K (F x).ring Γ(S, W))
    (hGroundB : let := (G y).ground; IsScalarTower K (G y).ring Γ(S, W))
    (a : (F x).ring ⟶ Γ(S, W)) (b : (G y).ring ⟶ Γ(S, W))
    (ha : a.hom = algebraMap (F x).ring Γ(S, W))
    (hb : b.hom = algebraMap (G y).ring Γ(S, W))
    (hA : hW.fromSpec ≫ i ≫ f = Spec.map a ≫ (F x).toOriginal)
    (hB : hW.fromSpec ≫ i = Spec.map b ≫ (G y).toOriginal) :
    let := (F x).ground
    let := (G y).ground
    let := hGroundA
    let := hGroundB
    let MF := actualCanonicalModuleAtlasLine F
    let MG := actualCanonicalModuleAtlasLine G
    let EF := actualCanonicalModuleAtlasLine_openImmersionIso (i ≫ f) (h₁ f i) F H
    let EG := actualCanonicalModuleAtlasLine_openImmersionIso i (h₂ f i) G H
    let R₁ := (Scheme.Modules.pullbackCongr hA).app MF ≪≫
      actualCanonicalModuleAtlasLine_affineFrameTensorIso F x a ha
    let R₂ := (Scheme.Modules.pullbackCongr hB).app MG ≪≫
      actualCanonicalModuleAtlasLine_affineFrameTensorIso G y b hb
    R₁.inv ≫ (actualCommonOpenAffineComparison f i hW.fromSpec EF EG).hom ≫ R₂.hom =
      (tilde.functor Γ(S, W)).map (((F x).line.extensionCompare (T := Γ(S, W))
        (G y).line).val.toModuleIso.hom) := by
  let U := (i ≫ f) ''ᵁ W
  obtain ⟨hU, hV, hS, hx, hy, e⟩ := actualCommonOpen_affineRefinement_images f i hRange hW hF hG
  have hxS : U ≤ ((H s).pushOpen (i ≫ f) (h₁ f i)).originalOpen := by
    change U ≤ ((H s).toOriginal ≫ i ≫ f).opensRange
    rw [Scheme.Hom.opensRange_comp]
    exact (i ≫ f).image_mono hH
  have hyS : f ⁻¹ᵁ U ≤ ((H s).pushOpen i (h₂ f i)).originalOpen := by
    change f ⁻¹ᵁ ((i ≫ f) ''ᵁ W) ≤ ((H s).toOriginal ≫ i).opensRange
    rw [actualCommonOpen_image_preimage f i hRange W, Scheme.Hom.opensRange_comp]
    exact i.image_mono hH
  exact actualCanonicalAtlas_commonOpenAffineComparison_fundamental f i F G H x y hW.fromSpec
    a b ha hb hA hB hGroundA hGroundB hU hV hS hx hy hxS hyS e

end WP.AlgebraicGeometry.MarkedCurves
