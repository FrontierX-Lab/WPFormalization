import Papers.WP.Proof.Geometry.Node.ProjectiveComparisonAffineCover

/-! The actual relative normalization of the fixed two-field generic map is
the unchanged two-P¹ cover. This follows from two genuine target affine
charts and Zariski locality. Its standard conic chart pullbacks and universal
factorizations retain the original generic and structure triangles. -/
noncomputable section
namespace WP.Geometry.ProjectiveNormalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial ProjectiveBranchCover
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NodeIntersection WP.Geometry.ProjectiveBranchCover
open scoped WP.Geometry.ProjectiveNormalization
variable (K : Type*) [Field K]

scoped instance comparison_isIso : IsIso (comparison K) := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover
    (P := MorphismProperty.isomorphisms Scheme) (comparisonChartCover K)).mpr
  intro b
  cases b
  · change IsIso (pullback.snd (comparison K) (branchChartEmbedding K))
    infer_instance
  · change IsIso (pullback.snd (comparison K) (infinityBranchChart K))
    infer_instance

open scoped WP.Geometry.ProjectiveNormalization

def normalizationIso : (genericMap K).normalization ≅ Source K := asIso (comparison K)

@[reassoc] theorem normalizationIso_hom_from :
    (normalizationIso K).hom ≫ coverMorphism K = (genericMap K).fromNormalization :=
  comparison_from K

@[reassoc] theorem normalizationIso_to_hom :
    (genericMap K).toNormalization ≫ (normalizationIso K).hom = genericToSource K :=
  comparison_to K

@[reassoc] theorem normalizationIso_inv_from :
    (normalizationIso K).inv ≫ (genericMap K).fromNormalization = coverMorphism K := by
  rw [← normalizationIso_hom_from, Iso.inv_hom_id_assoc]

@[reassoc] theorem normalizationIso_generic_inv :
    genericToSource K ≫ (normalizationIso K).inv = (genericMap K).toNormalization := by
  rw [← normalizationIso_to_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc] theorem normalizationIso_ground :
    (normalizationIso K).hom ≫ groundMorphism K =
      (genericMap K).fromNormalization ≫ ProjectiveNode.structureMorphism K := by
  rw [groundMorphism, normalizationIso_hom_from_assoc]

theorem fromNormalization_finite : IsFinite (genericMap K).fromNormalization := by
  rw [← normalizationIso_hom_from]
  let : IsFinite (coverMorphism K) := coverMorphism_finite K
  infer_instance

theorem fromNormalization_proper : IsProper (genericMap K).fromNormalization := by
  let : IsFinite (genericMap K).fromNormalization := fromNormalization_finite K
  infer_instance

def standardChart (i : Fin 3) : (ProjectiveNode.conic K).Opens :=
  Proj.basicOpen (ProjectiveNode.grading K) (ProjectiveNode.variableClass K i)

def comparisonOnStandardChart (i : Fin 3) :
    pullback (genericMap K).fromNormalization (standardChart K i).ι ⟶
      pullback (coverMorphism K) (standardChart K i).ι :=
  pullback.map _ _ _ _ (comparison K) (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using (comparison_from K).symm) (by simp)

@[reassoc] theorem comparisonOnStandardChart_fst (i : Fin 3) :
    comparisonOnStandardChart K i ≫
      pullback.fst (coverMorphism K) (standardChart K i).ι =
      pullback.fst (genericMap K).fromNormalization (standardChart K i).ι ≫ comparison K := by
  unfold comparisonOnStandardChart
  exact pullback.lift_fst _ _ _

@[reassoc] theorem comparisonOnStandardChart_snd (i : Fin 3) :
    comparisonOnStandardChart K i ≫
      pullback.snd (coverMorphism K) (standardChart K i).ι =
      pullback.snd (genericMap K).fromNormalization (standardChart K i).ι := by
  unfold comparisonOnStandardChart
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

scoped instance comparisonOnStandardChart_isIso (i : Fin 3) :
    IsIso (comparisonOnStandardChart K i) := by
  dsimp only [comparisonOnStandardChart]
  infer_instance

def standardNormalizationIso (i : Fin 3) :
    (pullback.snd (genericMap K) (standardChart K i).ι).normalization ≅
      pullback (coverMorphism K) (standardChart K i).ι :=
  asIso ((genericMap K).normalizationPullback (standardChart K i).ι) ≪≫
    asIso (comparisonOnStandardChart K i)

@[reassoc] theorem standardNormalizationIso_snd (i : Fin 3) :
    (standardNormalizationIso K i).hom ≫
      pullback.snd (coverMorphism K) (standardChart K i).ι =
      (pullback.snd (genericMap K) (standardChart K i).ι).fromNormalization := by
  change (genericMap K).normalizationPullback (standardChart K i).ι ≫
    comparisonOnStandardChart K i ≫ _ = _
  rw [comparisonOnStandardChart_snd, Scheme.Hom.normalizationPullback_snd]

@[reassoc] theorem standardNormalizationIso_generic (i : Fin 3) :
    (pullback.snd (genericMap K) (standardChart K i).ι).toNormalization ≫
      (standardNormalizationIso K i).hom ≫
        pullback.fst (coverMorphism K) (standardChart K i).ι =
      pullback.fst (genericMap K) (standardChart K i).ι ≫ genericToSource K := by
  change (pullback.snd (genericMap K) (standardChart K i).ι).toNormalization ≫
    (genericMap K).normalizationPullback (standardChart K i).ι ≫
      comparisonOnStandardChart K i ≫ _ = _
  rw [comparisonOnStandardChart_fst,
    Scheme.Hom.toNormalization_normalizationPullback_fst_assoc, comparison_to]

@[reassoc] theorem standardNormalizationIso_ground (i : Fin 3) :
    (standardNormalizationIso K i).hom ≫
      pullback.snd (coverMorphism K) (standardChart K i).ι ≫
        (standardChart K i).ι ≫ ProjectiveNode.structureMorphism K =
      (pullback.snd (genericMap K) (standardChart K i).ι).fromNormalization ≫
        (standardChart K i).ι ≫ ProjectiveNode.structureMorphism K := by
  rw [standardNormalizationIso_snd_assoc]

section Universal
variable {K} {T : Scheme} (f₁ : GenericScheme K ⟶ T)
  (f₂ : T ⟶ ProjectiveNode.conic K) [IsIntegralHom f₂]
  (H : genericMap K = f₁ ≫ f₂)

def coverNormalizationDesc : Source K ⟶ T :=
  (normalizationIso K).inv ≫ (genericMap K).normalizationDesc f₁ f₂ H

@[reassoc] theorem coverNormalizationDesc_generic :
    genericToSource K ≫ coverNormalizationDesc f₁ f₂ H = f₁ := by
  rw [coverNormalizationDesc, ← Category.assoc, normalizationIso_generic_inv,
    Scheme.Hom.toNormalization_normalizationDesc]

@[reassoc] theorem coverNormalizationDesc_structure :
    coverNormalizationDesc f₁ f₂ H ≫ f₂ = coverMorphism K := by
  rw [coverNormalizationDesc, Category.assoc, Scheme.Hom.normalizationDesc_comp,
    normalizationIso_inv_from]

include H in
theorem coverNormalization_universal : ∃! v : Source K ⟶ T,
    genericToSource K ≫ v = f₁ ∧ v ≫ f₂ = coverMorphism K := by
  refine ⟨coverNormalizationDesc f₁ f₂ H,
    ⟨coverNormalizationDesc_generic f₁ f₂ H, coverNormalizationDesc_structure f₁ f₂ H⟩, ?_⟩
  intro v hv
  apply (cancel_epi (normalizationIso K).hom).mp
  apply Scheme.Hom.normalization.hom_ext (genericMap K) _ _ f₂
  · rw [← Category.assoc, normalizationIso_to_hom, hv.1,
      ← Category.assoc, normalizationIso_to_hom, coverNormalizationDesc_generic]
  · rw [Category.assoc, hv.2, normalizationIso_hom_from]
  · rw [Category.assoc, coverNormalizationDesc_structure, normalizationIso_hom_from]
end Universal

def complexNormalizationIso : (genericMap ℂ).normalization ≅ Source ℂ := normalizationIso ℂ

theorem complexComparison_isIso : IsIso (comparison ℂ) := comparison_isIso ℂ

theorem complexInfinityChartComparison_isIso (i : Fin 2) :
    IsIso (comparisonOnStandardChart ℂ i.castSucc) := comparisonOnStandardChart_isIso ℂ i.castSucc

end WP.Geometry.ProjectiveNormalization
