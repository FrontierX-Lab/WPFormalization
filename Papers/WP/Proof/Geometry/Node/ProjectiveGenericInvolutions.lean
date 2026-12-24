import Papers.WP.Proof.Geometry.Node.ProjectiveGenericInfinityOverlap
import Papers.WP.Proof.Geometry.Node.ProjectiveNormalizationNodeChart

/-! Actual involutions on the fixed two-field generic source and two-P¹ cover.
The generic map into the cover is equivariant; no automorphism of the conic
is postulated or needed. -/
noncomputable section
namespace WP.Geometry.ProjectiveNormalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open ProjectiveNodeComponents ProjectiveBranchCover PolynomialFractionReciprocal
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveBranchCover WP.Geometry.ProjectiveNormalization
variable (K : Type*) [Field K]

def genericReciprocal : GenericScheme K ⟶ GenericScheme K :=
  Spec.map (CommRingCat.ofHom
    (RingHom.prodMap (reciprocal K).toRingHom (reciprocal K).toRingHom))

@[reassoc] theorem genericReciprocal_twice : genericReciprocal K ≫ genericReciprocal K = 𝟙 _ := by
  rw [genericReciprocal, ← Spec.map_comp]
  have h : CommRingCat.ofHom
      (RingHom.prodMap (reciprocal K).toRingHom (reciprocal K).toRingHom) ≫
      CommRingCat.ofHom
        (RingHom.prodMap (reciprocal K).toRingHom (reciprocal K).toRingHom) =
      𝟙 (CommRingCat.of (F K × F K)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    exact Prod.ext (reciprocal_twice K z.1) (reciprocal_twice K z.2)
  rw [h, Spec.map_id]

def genericReciprocalIso : GenericScheme K ≅ GenericScheme K :=
  ⟨genericReciprocal K, genericReciprocal K, genericReciprocal_twice K,
    genericReciprocal_twice K⟩

def sourceFlip : Source K ⟶ Source K :=
  coprod.map (flipIso K).hom (flipIso K).hom

@[reassoc] theorem sourceFlip_twice : sourceFlip K ≫ sourceFlip K = 𝟙 _ := by
  apply coprod.hom_ext <;>
    simp [sourceFlip, flipIso, flipMorphism_twice]

def sourceFlipIso : Source K ≅ Source K :=
  ⟨sourceFlip K, sourceFlip K, sourceFlip_twice K, sourceFlip_twice K⟩

private theorem reciprocal_fst :
    Spec.map (CommRingCat.ofHom (RingHom.fst (F K) (F K))) ≫ genericReciprocal K =
      Spec.map (CommRingCat.ofHom (reciprocal K).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (RingHom.fst (F K) (F K))) := by
  rw [genericReciprocal, ← Spec.map_comp, ← Spec.map_comp]
  rfl

private theorem reciprocal_snd :
    Spec.map (CommRingCat.ofHom (RingHom.snd (F K) (F K))) ≫ genericReciprocal K =
      Spec.map (CommRingCat.ofHom (reciprocal K).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (RingHom.snd (F K) (F K))) := by
  rw [genericReciprocal, ← Spec.map_comp, ← Spec.map_comp]
  rfl

@[reassoc] theorem genericToSource_equivariant : genericReciprocal K ≫ genericToSource K =
    genericToSource K ≫ sourceFlip K := by
  apply (cancel_epi (coprodSpec (F K) (F K))).mp
  apply coprod.hom_ext
  · rw [coprodSpec_inl_assoc, ← Category.assoc, reciprocal_fst, Category.assoc,
      ProjectiveLineInfinity.genericSource_left, ← Category.assoc,
      ProjectiveLineInfinity.genericPoint_flip, Category.assoc]
    rw [coprodSpec_inl_assoc]
    conv_rhs => rw [← Category.assoc, ProjectiveLineInfinity.genericSource_left,
      Category.assoc, sourceFlip, coprod.inl_map]
  · rw [coprodSpec_inr_assoc, ← Category.assoc, reciprocal_snd, Category.assoc,
      ProjectiveLineInfinity.genericSource_right, ← Category.assoc,
      ProjectiveLineInfinity.genericPoint_flip, Category.assoc]
    rw [coprodSpec_inr_assoc]
    conv_rhs => rw [← Category.assoc, ProjectiveLineInfinity.genericSource_right,
      Category.assoc, sourceFlip, coprod.inr_map]

end WP.Geometry.ProjectiveNormalization
