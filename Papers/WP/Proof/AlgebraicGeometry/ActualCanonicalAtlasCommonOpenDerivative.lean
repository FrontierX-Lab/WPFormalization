import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalSmoothComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasOpenDifferential

/-! The two actual open comparisons preserve the same original
canonical differential on the common open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X Y S : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
  [S.IsSeparated] {p : X ⟶ Spec (CommRingCat.of K)}
  (f : Y ⟶ X) (i : S ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion (i ≫ f)]
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x)
  (G : ∀ y : Y, ActualRelativeCanonicalModuleFrame (f ≫ p) y)
  (H : ∀ s : S, ActualRelativeCanonicalModuleFrame (i ≫ f ≫ p) s)

private abbrev hF : (i ≫ f) ≫ p = i ≫ f ≫ p := Category.assoc i f p
private abbrev hG : i ≫ (f ≫ p) = i ≫ f ≫ p := rfl
private abbrev EF := actualCanonicalModuleAtlasLine_openImmersionIso (i ≫ f) (hF f i) F H
private abbrev EG := actualCanonicalModuleAtlasLine_openImmersionIso i (hG f i) G H

set_option maxRecDepth 2450 in
set_option maxHeartbeats 2600000 in
-- Read the same actual base coefficient through the two scheme adjunctions.
/-- The two actual open comparisons have equal adjoint derivatives
on the same original affine common open. -/
theorem actualCanonicalAtlas_openComparison_adjoint_affineDerivative
    {U : X.Opens} {x : X} {y : Y} {s : S}
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (hW : IsAffineOpen ((i ≫ f) ⁻¹ᵁ U))
    (hx : U ≤ (F x).originalOpen) (hy : f ⁻¹ᵁ U ≤ (G y).originalOpen)
    (hxS : U ≤ ((H s).pushOpen (i ≫ f) (hF f i)).originalOpen)
    (hyS : f ⁻¹ᵁ U ≤ ((H s).pushOpen i (hG f i)).originalOpen) (a : Γ(X, U)) :
    let mf := actualCanonicalModuleAtlasLine F
    let mg := actualCanonicalModuleAtlasLine G
    let mh := actualCanonicalModuleAtlasLine H
    let s := (Scheme.Modules.pullbackPushforwardAdjunction (i ≫ f)).homEquiv mf mh (EF f i F H).hom
    let t := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv mg mh (EG f i G H).hom
    s.app U (actualCanonicalModuleAtlasLine_affineDerivative F hU hx a) =
      (show Γ(mh, (i ≫ f) ⁻¹ᵁ U) from
        t.app (f ⁻¹ᵁ U) (actualCanonicalModuleAtlasLine_affineDerivative G hV hy (f.app U a))) := by
  intro mf mg mh s₀ t₀
  have hx₀ := actualCanonicalModuleAtlasLine_openImmersionIso_adjoint_affineDerivative
    (i ≫ f) (hF f i) F H hU hW hx hxS a
  have hy₀ := actualCanonicalModuleAtlasLine_openImmersionIso_adjoint_affineDerivative
    i (hG f i) G H hV hW hy hyS (f.app U a)
  let h₁ := ((i ≫ f).preimage_mono hxS).trans ((H s).pushOpen_originalOpen (i ≫ f) (hF f i)).le
  let h₂ := (i.preimage_mono hyS).trans ((H s).pushOpen_originalOpen i (hG f i)).le
  change s₀.app U (actualCanonicalModuleAtlasLine_affineDerivative F hU hx a) =
    actualCanonicalModuleAtlasLine_affineDerivative H hW h₁ ((i ≫ f).app U a) at hx₀
  change t₀.app (f ⁻¹ᵁ U) (actualCanonicalModuleAtlasLine_affineDerivative G hV hy (f.app U a)) =
    actualCanonicalModuleAtlasLine_affineDerivative H hW h₂ (i.app (f ⁻¹ᵁ U) (f.app U a)) at hy₀
  exact hx₀.trans hy₀.symm

end WP.AlgebraicGeometry.MarkedCurves
