import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionCech
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeExpansionOverlapBaseChange
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeSectionExpandedScheme
import Papers.WP.Proof.AlgebraicGeometry.TwoOpenPushoutOverlap
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineLaurentSectionSplitting

/-! The actual derived structure-sheaf H¹ vanishes on the expanded affine nodal chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)

private abbrev left := overlapToNodalChart v false
private abbrev right := overlapToNodalChart u true

private def chartRing (b : Bool) : CommRingCat :=
  CommRingCat.of (NodeTensor.CoordinateRing B (if b then u else v))

private def chart (b : Bool) : Spec (chartRing u v b) ⟶ expandedCurve u v :=
  match b with
  | false => pushout.inl (left v) (right u)
  | true => pushout.inr (left v) (right u)

private instance (b : Bool) : IsOpenImmersion (chart u v b) := by
  cases b
  · change IsOpenImmersion (colimit.ι (span (left v) (right u)) WalkingSpan.left)
    infer_instance
  · change IsOpenImmersion (colimit.ι (span (left v) (right u)) WalkingSpan.right)
    infer_instance

private theorem chartCover : (chart u v false).opensRange ⊔ (chart u v true).opensRange = ⊤ := by
  apply top_unique
  intro z _
  let C := pushoutTwoChartCover (left v) (right u)
  obtain ⟨b, x, rfl⟩ := C.exists_eq z
  change Bool at b
  cases b
  · have h : (chart u v false).opensRange ≤
        (chart u v false).opensRange ⊔ (chart u v true).opensRange := le_sup_left
    exact h ⟨x, rfl⟩
  · have h : (chart u v true).opensRange ≤
        (chart u v false).opensRange ⊔ (chart u v true).opensRange := le_sup_right
    exact h ⟨x, rfl⟩

private abbrev overlap : Spec (CommRingCat.of (LaurentPolynomial B)) ⟶ expandedCurve u v :=
  left v ≫ chart u v false

private theorem overlap_range :
    (overlap u v).opensRange = (chart u v false).opensRange ⊓ (chart u v true).opensRange := by
  change ((left v) ≫ chart u v false).opensRange = _
  rw [Scheme.Hom.opensRange_comp]
  have h := pushoutLeft_preimage_right (left v) (right u)
  change (chart u v false) ⁻¹ᵁ (chart u v true).opensRange = (left v).opensRange at h
  rw [← h, Scheme.Hom.image_preimage_eq_opensRange_inf]

private theorem overlap_left_sections
    (h : (overlap u v).opensRange ≤ (chart u v false).opensRange) :
    (expandedCurve u v).presheaf.map (homOfLE h).op ≫ (affineImageSectionsIso (overlap u v)).hom =
      (affineImageSectionsIso (chart u v false)).hom ≫ CommRingCat.ofHom (leftOverlap v).toRingHom := by
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (R := NodeTensor.CoordinateRing B v) (S := LaurentPolynomial B) (overlapMap v false).toRingHom)) :=
    inferInstanceAs (IsOpenImmersion (left v))
  exact affineImageSectionsIso_naturality_of_eq _ _ _ rfl h

private theorem overlap_right_sections
    (h : (overlap u v).opensRange ≤ (chart u v true).opensRange) :
    (expandedCurve u v).presheaf.map (homOfLE h).op ≫ (affineImageSectionsIso (overlap u v)).hom =
      (affineImageSectionsIso (chart u v true)).hom ≫ CommRingCat.ofHom (rightOverlap u).toRingHom := by
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom
    (R := NodeTensor.CoordinateRing B u) (S := LaurentPolynomial B) (overlapMap u true).toRingHom)) :=
    inferInstanceAs (IsOpenImmersion (right u))
  exact affineImageSectionsIso_naturality_of_eq _ _ _
    (pushout.condition (f := left v) (g := right u)) h

private theorem overlap_section_difference
    (W : (expandedCurve u v).Opens) (hW : W = (overlap u v).opensRange)
    (h₀ : W ≤ (chart u v false).opensRange) (h₁ : W ≤ (chart u v true).opensRange)
    (c : Γ(expandedCurve u v, W)) :
    ∃ a₀ : Γ(expandedCurve u v, (chart u v false).opensRange),
    ∃ a₁ : Γ(expandedCurve u v, (chart u v true).opensRange),
      (expandedCurve u v).presheaf.map (homOfLE h₁).op a₁ -
        (expandedCurve u v).presheaf.map (homOfLE h₀).op a₀ = c := by
  subst W
  let E := affineImageSectionsIso (overlap u v)
  obtain ⟨a, ha⟩ := contractionCechDifferential_surjective u v (-E.hom c)
  let a₀ := (affineImageSectionsIso (chart u v false)).inv a.1
  let a₁ := (affineImageSectionsIso (chart u v true)).inv a.2
  refine ⟨a₀, a₁, ?_⟩
  have hn₀ := ConcreteCategory.congr_hom (overlap_left_sections u v h₀) a₀
  have hn₁ := ConcreteCategory.congr_hom (overlap_right_sections u v h₁) a₁
  change E.hom ((expandedCurve u v).presheaf.map (homOfLE h₀).op a₀) =
    leftOverlap v ((affineImageSectionsIso (chart u v false)).hom a₀) at hn₀
  change E.hom ((expandedCurve u v).presheaf.map (homOfLE h₁).op a₁) =
    rightOverlap u ((affineImageSectionsIso (chart u v true)).hom a₁) at hn₁
  dsimp only [a₀] at hn₀
  dsimp only [a₁] at hn₁
  rw [Iso.inv_hom_id_apply] at hn₀ hn₁
  apply E.commRingCatIsoToRingEquiv.injective
  change E.hom (_ - _) = E.hom c
  rw [map_sub, hn₀, hn₁, ← neg_sub]
  change -contractionCechDifferential u v a = E.hom c
  rw [ha, neg_neg]

/-- The actual expansion of the affine nodal chart has zero native structure-sheaf H¹. -/
theorem expandedCurve_structureH1_subsingleton :
    letI := structureHasExt (expandedCurve u v)
    Subsingleton ((structureAb (expandedCurve u v)).H 1) :=
  subsingleton_structure_H1_of_two_affine_charts (chartRing u v) (chart u v) (chartCover u v)
    (overlap_section_difference u v _ (overlap_range u v).symm inf_le_left inf_le_right)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
