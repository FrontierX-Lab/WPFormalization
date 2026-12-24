import Papers.WP.Proof.AlgebraicGeometry.ActualExpandedContractionTensorCharts
import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeContractionStructureH1

/-! Native structure-sheaf H¹ on the actual expanded flat affine contraction chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.AffineH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

variable {B : Type} [CommRing B] (u v : B)
private abbrev A := OriginalRing u v
private abbrev L := LeftChart v
private abbrev R := RightChart u
private abbrev O := LaurentPolynomial B

attribute [local instance] contractionCechChartRing contractionCechLeftAlgebra contractionCechRightAlgebra
  contractionCechOverlapAlgebra contractionCechLeftSMul contractionCechRightSMul contractionCechOverlapSMul
  contractionCechLeftModule contractionCechRightModule contractionCechOverlapModule

variable (T : Type) [CommRing T] [Algebra (A u v) T]
private abbrev t := Spec.map (CommRingCat.ofHom (algebraMap (A u v) T))
private abbrev E := expandedEtaleChart u v (t u v T)
private abbrev jL := expandedContractionTensorLeft u v T
private abbrev jR := expandedContractionTensorRight u v T
private abbrev jO := expandedContractionTensorOverlap u v T

private def tensorChartRing (b : Bool) : CommRingCat.{0} :=
  match b with
  | false => CommRingCat.of (T ⊗[A u v] L v)
  | true => CommRingCat.of (T ⊗[A u v] R u)

private def tensorChart (b : Bool) : Spec (tensorChartRing u v T b) ⟶ E u v T :=
  match b with
  | false => jL u v T
  | true => jR u v T

private instance (b : Bool) : IsOpenImmersion (tensorChart u v T b) := by
  cases b <;> dsimp only [tensorChart] <;> infer_instance

private theorem tensorOverlap_left_sections (h : (jO u v T).opensRange ≤ (jL u v T).opensRange) :
    (E u v T).presheaf.map (homOfLE h).op ≫ (affineImageSectionsIso (jO u v T)).hom =
      (affineImageSectionsIso (jL u v T)).hom ≫ CommRingCat.ofHom (contractionCechLeftTensorRestriction u v T).toRingHom := by
  let a := Spec.map (CommRingCat.ofHom (contractionCechLeftTensorRestriction u v T).toRingHom)
  have hMap : a ≫ jL u v T = jO u v T := expandedContractionTensorOverlap_left u v T
  let : IsOpenImmersion (a ≫ jL u v T) := hMap.symm ▸ inferInstanceAs (IsOpenImmersion (jO u v T))
  let : IsOpenImmersion a := IsOpenImmersion.of_comp a (jL u v T)
  exact affineImageSectionsIso_naturality_of_eq _ _ _ hMap.symm h

private theorem tensorOverlap_right_sections (h : (jO u v T).opensRange ≤ (jR u v T).opensRange) :
    (E u v T).presheaf.map (homOfLE h).op ≫ (affineImageSectionsIso (jO u v T)).hom =
      (affineImageSectionsIso (jR u v T)).hom ≫ CommRingCat.ofHom (contractionCechRightTensorRestriction u v T).toRingHom := by
  let a := Spec.map (CommRingCat.ofHom (contractionCechRightTensorRestriction u v T).toRingHom)
  have hMap : a ≫ jR u v T = jO u v T := expandedContractionTensorOverlap_right u v T
  let : IsOpenImmersion (a ≫ jR u v T) := hMap.symm ▸ inferInstanceAs (IsOpenImmersion (jO u v T))
  let : IsOpenImmersion a := IsOpenImmersion.of_comp a (jR u v T)
  exact affineImageSectionsIso_naturality_of_eq _ _ _ hMap.symm h

variable [Module.Flat (A u v) T]

private theorem tensorOverlap_section_difference
    (W : (E u v T).Opens) (hW : W = (jO u v T).opensRange)
    (h₀ : W ≤ (jL u v T).opensRange) (h₁ : W ≤ (jR u v T).opensRange)
    (c : Γ(E u v T, W)) :
    ∃ a₀ : Γ(E u v T, (jL u v T).opensRange),
    ∃ a₁ : Γ(E u v T, (jR u v T).opensRange),
      (E u v T).presheaf.map (homOfLE h₁).op a₁ -
        (E u v T).presheaf.map (homOfLE h₀).op a₀ = c := by
  subst W
  let e := affineImageSectionsIso (jO u v T)
  obtain ⟨a, ha⟩ := contractionCechTensorDifference_surjective u v T (-e.hom c)
  let a₀ := (affineImageSectionsIso (jL u v T)).inv a.1
  let a₁ := (affineImageSectionsIso (jR u v T)).inv a.2
  refine ⟨a₀, a₁, ?_⟩
  have hn₀ := ConcreteCategory.congr_hom (tensorOverlap_left_sections u v T h₀) a₀
  have hn₁ := ConcreteCategory.congr_hom (tensorOverlap_right_sections u v T h₁) a₁
  change e.hom ((E u v T).presheaf.map (homOfLE h₀).op a₀) =
    contractionCechLeftTensorRestriction u v T ((affineImageSectionsIso (jL u v T)).hom a₀) at hn₀
  change e.hom ((E u v T).presheaf.map (homOfLE h₁).op a₁) =
    contractionCechRightTensorRestriction u v T ((affineImageSectionsIso (jR u v T)).hom a₁) at hn₁
  dsimp only [a₀] at hn₀
  dsimp only [a₁] at hn₁
  rw [Iso.inv_hom_id_apply] at hn₀
  rw [Iso.inv_hom_id_apply] at hn₁
  apply e.commRingCatIsoToRingEquiv.injective
  change e.hom (_ - _) = e.hom c
  rw [map_sub, hn₀, hn₁, ← neg_sub]
  change -contractionCechTensorDifference u v T a = e.hom c
  rw [ha, neg_neg]

/-- The actual expanded chart over an arbitrary flat affine map to the
original nodal curve has vanishing native structure-sheaf H¹. -/
theorem expandedContractionTensor_structureH1_subsingleton :
    letI := structureHasExt (E u v T)
    Subsingleton ((structureAb (E u v T)).H 1) :=
  subsingleton_structure_H1_of_two_affine_charts (tensorChartRing u v T) (tensorChart u v T)
    (expandedContractionTensorCharts_cover u v T)
    (tensorOverlap_section_difference u v T _ (expandedContractionTensorOverlap_range u v T).symm
      inf_le_left inf_le_right)

end WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
