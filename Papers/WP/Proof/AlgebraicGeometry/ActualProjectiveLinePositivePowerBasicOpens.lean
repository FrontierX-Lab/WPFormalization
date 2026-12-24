import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowers

/-! Basic opens of the original nonnegative-degree projective-line coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.ProjectiveH1

variable (K : Type) [Field K]

/-- The literal positive polynomial coefficient cuts out the Laurent
intersection on either of the original affine charts. -/
theorem linePositivePowerChartCoordinate_basicOpen (i : Bool) {d : ℕ} (hd : 0 < d) :
    (projectiveLine K).basicOpen (linePositivePowerChartCoordinate K i ^ d) =
      (lineOverlap K).opensRange := by
  let f := linePolynomialChart K i
  let W := (lineOverlap K).opensRange
  let a := linePositivePowerChartCoordinate K i
  let R := CommRingCat.of (Polynomial K)
  let V := (projectiveLine K).basicOpen a
  change (projectiveLine K).basicOpen (a ^ d) = W
  rw [Scheme.basicOpen_pow _ _ hd]
  change V = W
  have hW : W ≤ f.opensRange := by
    dsimp [W, f]
    rw [lineOverlap_range]
    cases i
    · exact inf_le_left
    · exact inf_le_right
  have hFac : lineOverlap K =
      Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K i)) ≫ f := by
    cases i
    · rfl
    · exact lineLaurent_square K
  let g := Spec.map (CommRingCat.ofHom (lineLaurentPolynomial K i))
  have hRanges : W = (g ≫ f).opensRange := by
    apply SetLike.coe_injective
    exact congrArg (fun h : _ ⟶ projectiveLine K => Set.range h) hFac
  have hPreW : f ⁻¹ᵁ W = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) := by
    rw [hRanges, Scheme.Hom.opensRange_comp, f.preimage_image_eq]
    exact lineLaurentPolynomial_range K i
  have hTop : f ⁻¹ᵁ f.opensRange = ⊤ := f.preimage_opensRange
  have hCoeff : (Scheme.ΓSpecIso R).hom (f.appLE f.opensRange ⊤ hTop.ge a) = Polynomial.X := by
    rw [← imageSections_inv f]
    exact (affineImageSectionsIso f).commRingCatIsoToRingEquiv.apply_symm_apply _
  have hPreV : f ⁻¹ᵁ V = PrimeSpectrum.basicOpen (Polynomial.X : Polynomial K) := by
    change f ⁻¹ᵁ (projectiveLine K).basicOpen a = _
    rw [Scheme.preimage_basicOpen]
    have eqOpen := (Spec R).basicOpen_res (f.app f.opensRange a) (homOfLE hTop.ge).op
    change (Spec R).basicOpen (f.appLE f.opensRange ⊤ hTop.ge a) =
      ⊤ ⊓ (Spec R).basicOpen (f.app f.opensRange a) at eqOpen
    rw [top_inf_eq] at eqOpen
    rw [← eqOpen, basicOpen_eq_of_affine', hCoeff]
  have hImage := congrArg (fun U : (Spec R).Opens => f ''ᵁ U) (hPreV.trans hPreW.symm)
  rwa [f.image_preimage_eq_opensRange_inf, f.image_preimage_eq_opensRange_inf,
    inf_eq_right.mpr (show V ≤ f.opensRange from (projectiveLine K).basicOpen_le a),
    inf_eq_right.mpr hW] at hImage

end WP.AlgebraicGeometry.ProjectiveH1
