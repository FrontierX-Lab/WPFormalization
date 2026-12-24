import Papers.WP.Proof.Geometry.Node.ProjectiveGenericInvolutions

/-! A genuine involution on the actual relative normalizer. It is built with
normalizationDesc for the new integral structure map C ≫ flipY ≫ cover,
not by declaring flipY to descend to the conic. Both triangles are proved. -/
noncomputable section
namespace WP.Geometry.ProjectiveNormalization
open AlgebraicGeometry CategoryTheory ProjectiveBranchCover
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveBranchCover WP.Geometry.ProjectiveNormalization
variable (K : Type*) [Field K]

scoped instance comparisonIntegral : IsIntegralHom (comparison K) := comparison_integral K
open scoped WP.Geometry.ProjectiveNormalization

def flippedStructure : (genericMap K).normalization ⟶ ProjectiveNode.conic K :=
  comparison K ≫ sourceFlip K ≫ coverMorphism K

scoped instance flippedStructure_integral : IsIntegralHom (flippedStructure K) := by
  let : IsIso (sourceFlip K) := (sourceFlipIso K).isIso_hom
  dsimp only [flippedStructure]
  infer_instance

theorem flipped_factorization : genericMap K =
    (genericReciprocal K ≫ (genericMap K).toNormalization) ≫ flippedStructure K := by
  rw [flippedStructure, Category.assoc,
    ← Category.assoc (genericMap K).toNormalization (comparison K), comparison_to,
    genericToSource_equivariant_assoc, sourceFlip_twice_assoc]
  rfl

def normalizerFlip : (genericMap K).normalization ⟶ (genericMap K).normalization :=
  (genericMap K).normalizationDesc
    (genericReciprocal K ≫ (genericMap K).toNormalization)
    (flippedStructure K) (flipped_factorization K)

@[reassoc] theorem normalizerFlip_to : (genericMap K).toNormalization ≫ normalizerFlip K =
    genericReciprocal K ≫ (genericMap K).toNormalization :=
  (genericMap K).toNormalization_normalizationDesc _ _ _

@[reassoc] theorem normalizerFlip_from : normalizerFlip K ≫ flippedStructure K =
    (genericMap K).fromNormalization :=
  (genericMap K).normalizationDesc_comp _ _ _

theorem normalizerFlip_comparison_flip :
    normalizerFlip K ≫ comparison K ≫ sourceFlip K = comparison K := by
  apply comparison_unique K
  · rw [normalizerFlip_to_assoc,
      ← Category.assoc (genericMap K).toNormalization (comparison K), comparison_to,
      ← Category.assoc, genericToSource_equivariant, Category.assoc,
      sourceFlip_twice, Category.comp_id]
  · exact normalizerFlip_from K

@[reassoc] theorem normalizerFlip_comparison : normalizerFlip K ≫ comparison K =
    comparison K ≫ sourceFlip K := by
  have h := congrArg (fun f => f ≫ sourceFlip K) (normalizerFlip_comparison_flip K)
  simpa only [Category.assoc, sourceFlip_twice, Category.comp_id] using h

theorem normalizerFlip_twice : normalizerFlip K ≫ normalizerFlip K = 𝟙 _ := by
  apply Scheme.Hom.normalization.hom_ext (genericMap K) _ _
    (genericMap K).fromNormalization
  · rw [normalizerFlip_to_assoc, normalizerFlip_to,
      ← Category.assoc, genericReciprocal_twice, Category.id_comp, Category.comp_id]
  · rw [← comparison_from, Category.assoc, normalizerFlip_comparison_assoc,
      normalizerFlip_comparison_assoc, sourceFlip_twice_assoc]
  · exact Category.id_comp _

def normalizerFlipIso : (genericMap K).normalization ≅ (genericMap K).normalization :=
  ⟨normalizerFlip K, normalizerFlip K, normalizerFlip_twice K, normalizerFlip_twice K⟩

end WP.Geometry.ProjectiveNormalization
