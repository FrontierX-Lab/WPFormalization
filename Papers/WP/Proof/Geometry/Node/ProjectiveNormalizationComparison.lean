import Papers.WP.Proof.Geometry.Node.ProjectiveGenericSource
import Papers.WP.Proof.Geometry.Node.NormalizationSourceIso

/-! The same generic source has the old actual node normalization, and its
true global relative normalization maps integrally to the proved two-P¹ cover.
No global isomorphism is assumed or asserted here. -/
noncomputable section
namespace WP.Geometry.ProjectiveNormalization
open AlgebraicGeometry CategoryTheory NodeAlgebra NodeBranchFinite NodeNormalization
open ProjectiveBranchCover
open scoped WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NodeIntersection WP.Geometry.ProjectiveBranchCover
open scoped WP.Geometry.ProjectiveNormalization

variable (K : Type*) [Field K]

def nodeNormalizationIso :
    (genericNode K).normalization ≅ Spec (CommRingCat.of (BranchProduct K)) :=
  NormalizationTransport.sourceIso (totalQuotientMorphism K) (genericNode K)
      (fractionSourceIso K) (genericNode_sourceIso K) ≪≫ (relativeNormalizationIso K).symm

theorem nodeNormalizationIso_from : (nodeNormalizationIso K).hom ≫ branchMorphism K =
    (genericNode K).fromNormalization := by
  change (NormalizationTransport.sourceIso _ _ _ _).hom ≫
    (relativeNormalizationIso K).inv ≫ branchMorphism K = _
  rw [← fromNormalization_eq, NormalizationTransport.sourceIso_hom_from]

theorem nodeNormalizationIso_to : (genericNode K).toNormalization ≫
    (nodeNormalizationIso K).hom = genericToBranches K := by
  change (genericNode K).toNormalization ≫
    (NormalizationTransport.sourceIso _ _ _ _).hom ≫ (relativeNormalizationIso K).inv = _
  rw [← Category.assoc, NormalizationTransport.sourceIso_to_hom, Category.assoc]
  rw [← totalToBranches_normalizationIso K]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact (genericToBranches_sourceIso K).symm

scoped instance coverIntegral : IsIntegralHom (coverMorphism K) := by
  let : IsFinite (coverMorphism K) := coverMorphism_finite K
  infer_instance
open scoped WP.Geometry.ProjectiveNormalization

def comparison : (genericMap K).normalization ⟶ Source K :=
  (genericMap K).normalizationDesc (genericToSource K) (coverMorphism K) rfl

theorem comparison_from : comparison K ≫ coverMorphism K = (genericMap K).fromNormalization :=
  (genericMap K).normalizationDesc_comp _ _ _

theorem comparison_to : (genericMap K).toNormalization ≫ comparison K = genericToSource K :=
  (genericMap K).toNormalization_normalizationDesc _ _ _

theorem comparison_integral : IsIntegralHom (comparison K) := by
  have : IsIntegralHom (comparison K ≫ coverMorphism K) := by
    rw [comparison_from]
    infer_instance
  exact .of_comp _ (coverMorphism K)

theorem comparison_unique (v : (genericMap K).normalization ⟶ Source K)
    (hv₁ : (genericMap K).toNormalization ≫ v = genericToSource K)
    (hv₂ : v ≫ coverMorphism K = (genericMap K).fromNormalization) : v = comparison K := by
  apply Scheme.Hom.normalization.hom_ext (genericMap K) _ _ (coverMorphism K)
  · rw [hv₁, comparison_to]
  · exact hv₂
  · exact comparison_from K

def complexComparison : (genericMap ℂ).normalization ⟶ Source ℂ := comparison ℂ

theorem complexComparison_integral : IsIntegralHom complexComparison := comparison_integral ℂ

end WP.Geometry.ProjectiveNormalization
