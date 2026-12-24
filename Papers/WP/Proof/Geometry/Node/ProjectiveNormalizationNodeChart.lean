import Papers.WP.Proof.Geometry.Node.ProjectiveNormalizationComparison

/-! Smooth base change identifies the actual global normalization on the
fixed node chart. The comparison on this chart is the old branch model iso.
The global comparison is not asserted to be an isomorphism. -/
noncomputable section
namespace WP.Geometry.ProjectiveNormalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NodeAlgebra NodeBranchFinite
open NodeNormalization ProjectiveBranchCover
open scoped WP.Geometry.NodeBranchFinite WP.Geometry.NodeNormalization
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NodeIntersection WP.Geometry.ProjectiveBranchCover
open scoped WP.Geometry.ProjectiveNormalization

variable (K : Type*) [Field K]

theorem genericChart_isPullback : IsPullback (𝟙 (GenericScheme K)) (genericNode K)
    (genericMap K) (ProjectiveNode.nodeChartEmbedding K) :=
  IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, ← genericMap_node]⟩

abbrev GenericChart := pullback (genericMap K) (ProjectiveNode.nodeChartEmbedding K)

def genericChartSourceIso : GenericChart K ≅ GenericScheme K :=
  (genericChart_isPullback K).isoPullback.symm

theorem genericChartMap_sourceIso :
    pullback.snd (genericMap K) (ProjectiveNode.nodeChartEmbedding K) =
      (genericChartSourceIso K).hom ≫ genericNode K :=
  (genericChart_isPullback K).isoPullback_inv_snd.symm

def chartSourceNormalizationIso :
    (pullback.snd (genericMap K) (ProjectiveNode.nodeChartEmbedding K)).normalization ≅
      (genericNode K).normalization :=
  NormalizationTransport.sourceIso (genericNode K)
    (pullback.snd (genericMap K) (ProjectiveNode.nodeChartEmbedding K))
      (genericChartSourceIso K) (genericChartMap_sourceIso K)

def normalizationChartIso : (genericNode K).normalization ≅
    pullback (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K) :=
  (chartSourceNormalizationIso K).symm ≪≫
    asIso ((genericMap K).normalizationPullback (ProjectiveNode.nodeChartEmbedding K))

@[reassoc] theorem normalizationChartIso_snd : (normalizationChartIso K).hom ≫
    pullback.snd (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K) =
      (genericNode K).fromNormalization := by
  change (chartSourceNormalizationIso K).inv ≫
    (genericMap K).normalizationPullback (ProjectiveNode.nodeChartEmbedding K) ≫ _ = _
  rw [Scheme.Hom.normalizationPullback_snd]
  exact NormalizationTransport.sourceIso_inv_from _ _ _ _

@[reassoc] theorem normalizationChartIso_generic : (genericNode K).toNormalization ≫
    (normalizationChartIso K).hom ≫
      pullback.fst (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K) =
        (genericMap K).toNormalization := by
  change (genericNode K).toNormalization ≫
    (chartSourceNormalizationIso K).inv ≫
      (genericMap K).normalizationPullback (ProjectiveNode.nodeChartEmbedding K) ≫ _ = _
  dsimp only [chartSourceNormalizationIso]
  rw [← Category.assoc, NormalizationTransport.sourceIso_to_inv, Category.assoc,
    Scheme.Hom.toNormalization_normalizationPullback_fst]
  change (genericChart_isPullback K).isoPullback.hom ≫
    pullback.fst (genericMap K) (ProjectiveNode.nodeChartEmbedding K) ≫ _ = _
  rw [← Category.assoc, IsPullback.isoPullback_hom_fst, Category.id_comp]

def comparisonOnNodeChart :
    pullback (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K) ⟶
      NodeChartPullback K :=
  pullback.map (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K)
    (coverMorphism K) (ProjectiveNode.nodeChartEmbedding K) (comparison K) (𝟙 _) (𝟙 _)
      (by simpa only [Category.comp_id] using (comparison_from K).symm) (by simp)

@[reassoc] theorem comparisonOnNodeChart_fst : comparisonOnNodeChart K ≫
    pullback.fst (coverMorphism K) (ProjectiveNode.nodeChartEmbedding K) =
      pullback.fst (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K) ≫
        comparison K := by
  unfold comparisonOnNodeChart
  exact pullback.lift_fst _ _ _

@[reassoc] theorem comparisonOnNodeChart_snd : comparisonOnNodeChart K ≫
    pullback.snd (coverMorphism K) (ProjectiveNode.nodeChartEmbedding K) =
      pullback.snd (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K) := by
  unfold comparisonOnNodeChart
  change pullback.lift _ _ _ ≫ pullback.snd _ _ = _
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

@[reassoc] theorem coverChartIso_hom_branch : (nodeChartPullbackIso K).hom ≫ branchMorphism K =
    pullback.snd (coverMorphism K) (ProjectiveNode.nodeChartEmbedding K) := by
  rw [← nodeChartPullbackIso_inv_snd, Iso.hom_inv_id_assoc]

@[reassoc] theorem coverChartIso_hom_chart : (nodeChartPullbackIso K).hom ≫ branchChartEmbedding K =
    pullback.fst (coverMorphism K) (ProjectiveNode.nodeChartEmbedding K) := by
  rw [← nodeChartPullbackIso_inv_fst, Iso.hom_inv_id_assoc]


theorem comparisonOnNodeChart_identification : (normalizationChartIso K).hom ≫
    comparisonOnNodeChart K ≫ (nodeChartPullbackIso K).hom = (nodeNormalizationIso K).hom := by
  let : IsFinite (branchMorphism K) := branchMorphism_finite K
  apply Scheme.Hom.normalization.hom_ext (genericNode K) _ _ (branchMorphism K)
  · rw [nodeNormalizationIso_to]
    apply (cancel_mono (branchChartEmbedding K)).mp
    simp only [Category.assoc]
    rw [coverChartIso_hom_chart, comparisonOnNodeChart_fst,
      normalizationChartIso_generic_assoc, comparison_to]
    rfl
  · simp only [Category.assoc]
    rw [coverChartIso_hom_branch, comparisonOnNodeChart_snd, normalizationChartIso_snd]
  · exact nodeNormalizationIso_from K

theorem comparisonOnNodeChart_isIso : IsIso (comparisonOnNodeChart K) := by
  let : IsIso ((normalizationChartIso K).hom ≫ comparisonOnNodeChart K ≫
      (nodeChartPullbackIso K).hom) := by
    rw [comparisonOnNodeChart_identification]
    infer_instance
  let : IsIso (comparisonOnNodeChart K ≫ (nodeChartPullbackIso K).hom) :=
    IsIso.of_isIso_comp_left (normalizationChartIso K).hom _
  exact IsIso.of_isIso_comp_right (comparisonOnNodeChart K) (nodeChartPullbackIso K).hom

def normalizationNodeChartSpecIso :
    pullback (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K) ≅
      Spec (CommRingCat.of (BranchProduct K)) :=
  (normalizationChartIso K).symm ≪≫ nodeNormalizationIso K

theorem normalizationNodeChartSpecIso_inv_snd : (normalizationNodeChartSpecIso K).inv ≫
    pullback.snd (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K) =
      branchMorphism K := by
  change (nodeNormalizationIso K).inv ≫ (normalizationChartIso K).hom ≫ _ = _
  rw [normalizationChartIso_snd, ← nodeNormalizationIso_from, Iso.inv_hom_id_assoc]

theorem comparisonOnNodeChart_specSquare : comparisonOnNodeChart K ≫
    (nodeChartPullbackIso K).hom = (normalizationNodeChartSpecIso K).hom := by
  apply (cancel_epi (normalizationChartIso K).hom).mp
  rw [comparisonOnNodeChart_identification]
  change _ = (normalizationChartIso K).hom ≫
    (normalizationChartIso K).inv ≫ (nodeNormalizationIso K).hom
  rw [Iso.hom_inv_id_assoc]

def complexNormalizationNodeChartSpecIso :
    pullback (genericMap ℂ).fromNormalization (ProjectiveNode.nodeChartEmbedding ℂ) ≅
      Spec (CommRingCat.of (BranchProduct ℂ)) := normalizationNodeChartSpecIso ℂ

theorem complexComparisonOnNodeChart_isIso : IsIso (comparisonOnNodeChart ℂ) :=
  comparisonOnNodeChart_isIso ℂ

end WP.Geometry.ProjectiveNormalization
