import Papers.WP.Proof.Geometry.RelativeProjectiveLineCharts

/-! The actual coordinate evaluations and the overlap basic open of the
original relative projective line over a general affine ground ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Polynomial LaurentPolynomial
open WP.Geometry.RelativeP1 WP.AlgebraicGeometry.ProjectiveH1
open scoped WP.Geometry.RelativeP1

namespace WP.Geometry.RelativeP1

variable {K R : Type} [Field K] [CommRing R] (ρ : Polynomial K →+* R)

/-- The actual relative Laurent overlap, as a single open immersion. -/
def laurentOverlap : Spec (CommRingCat.of (LaurentPolynomial R)) ⟶ Line K R ρ :=
  overlapMorphism R false ≫ polynomialChart K R ρ false

instance laurentOverlap_open : IsOpenImmersion (laurentOverlap ρ) := by
  dsimp only [laurentOverlap]
  infer_instance

theorem laurentOverlap_polynomialChart (b : Bool) :
    laurentOverlap ρ = overlapMorphism R b ≫ polynomialChart K R ρ b := by
  cases b
  · rfl
  · exact overlap_square K R ρ

/-- The overlap is the actual intersection of the two relative polynomial charts. -/
theorem laurentOverlap_range : (laurentOverlap ρ).opensRange =
    (polynomialChart K R ρ false).opensRange ⊓ (polynomialChart K R ρ true).opensRange := by
  change (overlapMorphism R false ≫ polynomialChart K R ρ false).opensRange = _
  rw [Scheme.Hom.opensRange_comp, overlapMorphism_range,
    ← primary_preimage_infinity K R ρ, Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm]

/-- True sections on a chart restrict to the actual signed Laurent ring map. -/
theorem laurentOverlap_sections (b : Bool)
    (h : (laurentOverlap ρ).opensRange ≤ (polynomialChart K R ρ b).opensRange) :
    (Line K R ρ).presheaf.map (homOfLE h).op ≫ (affineImageSectionsIso (laurentOverlap ρ)).hom =
      (affineImageSectionsIso (polynomialChart K R ρ b)).hom ≫
        CommRingCat.ofHom (overlapRingMap R b) := by
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom (overlapRingMap R b))) :=
    overlapMorphism_open R b
  exact affineImageSectionsIso_naturality_of_eq _ _ _ (laurentOverlap_polynomialChart ρ b) h

/-- The coordinate of one relative chart cuts out the actual shared Laurent open. -/
theorem laurentOverlap_basicOpen (b : Bool) :
    (Line K R ρ).basicOpen ((affineImageSectionsIso (polynomialChart K R ρ b)).inv X) =
      (laurentOverlap ρ).opensRange := by
  let j := polynomialChart K R ρ b
  let c := (affineImageSectionsIso j).inv (X : Polynomial R)
  have hRange : (laurentOverlap ρ).opensRange = j ''ᵁ (overlapMorphism R b).opensRange := by
    refine (TopologicalSpace.Opens.ext ?_).trans (Scheme.Hom.opensRange_comp _ _)
    change Set.range (laurentOverlap ρ) = Set.range (overlapMorphism R b ≫ j)
    rw [laurentOverlap_polynomialChart ρ b]
  have hTop : (⊤ : (Spec (CommRingCat.of (Polynomial R))).Opens) ≤ j ⁻¹ᵁ j.opensRange := by
    rw [Scheme.Hom.preimage_opensRange]
  have hc : j.appLE j.opensRange ⊤ hTop c = (Scheme.ΓSpecIso _).inv X := by
    rw [← imageSections_inv]
    change (IsOpenImmersion.ΓIsoTop j).inv
      ((IsOpenImmersion.ΓIsoTop j).hom ((Scheme.ΓSpecIso _).inv X)) = _
    exact Iso.hom_inv_id_apply _ _
  have hPre : j ⁻¹ᵁ (Line K R ρ).basicOpen c = PrimeSpectrum.basicOpen (X : Polynomial R) := by
    rw [Scheme.preimage_basicOpen, ← basicOpen_eq_of_affine (R := CommRingCat.of (Polynomial R)) X,
      ← hc, Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res, top_inf_eq]
  change (Line K R ρ).basicOpen c = _
  rw [hRange, overlapMorphism_range, ← hPre, j.image_preimage_eq_opensRange_inf,
    inf_eq_right.mpr ((Line K R ρ).basicOpen_le c)]

end WP.Geometry.RelativeP1
