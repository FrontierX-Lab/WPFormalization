import Papers.WP.Proof.Geometry.Node.ProjectiveNormalizerInvolution

/-! The comparison is an isomorphism on the actual main and infinity
polynomial charts of the two-P¹ target. The first is the old node Cartesian
square; the second is transported by the proved actual involutions. -/
noncomputable section
namespace WP.Geometry.ProjectiveNormalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open NodeAlgebra NodeBranchFinite ProjectiveNodeComponents ProjectiveBranchCover
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NodeIntersection WP.Geometry.ProjectiveBranchCover
open scoped WP.Geometry.ProjectiveNormalization
variable (K : Type*) [Field K]

def mainChartComparison :
    pullback (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K) ⟶
      Spec (CommRingCat.of (BranchProduct K)) :=
  comparisonOnNodeChart K ≫ (nodeChartPullbackIso K).hom

scoped instance mainChartComparison_isIso : IsIso (mainChartComparison K) := by
  let : IsIso (comparisonOnNodeChart K) := comparisonOnNodeChart_isIso K
  dsimp only [mainChartComparison]
  infer_instance

@[reassoc] theorem mainChartComparison_square : mainChartComparison K ≫ branchChartEmbedding K =
    pullback.fst (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K) ≫
      comparison K := by
  rw [mainChartComparison, Category.assoc, coverChartIso_hom_chart,
    comparisonOnNodeChart_fst]

theorem mainChartComparison_isPullback : IsPullback
    (pullback.fst (genericMap K).fromNormalization (ProjectiveNode.nodeChartEmbedding K))
    (mainChartComparison K) (comparison K) (branchChartEmbedding K) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ (mainChartComparison_square K).symm
  have hz : (ProjectiveNode.nodeChartEmbedding K).opensRange = ProjectiveNode.zChart K := by
    change (((ProjectiveNode.zChartNodeIso K).inv ≫ (ProjectiveNode.zChart K).ι).opensRange) = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
  rw [← branchChart_preimage, ← Scheme.Hom.comp_preimage, comparison_from,
    Scheme.Hom.opensRange_pullbackFst, hz]

scoped instance mainChartPullback_isIso :
    IsIso (pullback.snd (comparison K) (branchChartEmbedding K)) := by
  rw [← (mainChartComparison_isPullback K).isoPullback_inv_snd]
  infer_instance

def infinityBranchChart : Spec (CommRingCat.of (BranchProduct K)) ⟶ Source K :=
  branchChartEmbedding K ≫ sourceFlip K

scoped instance infinityBranchChart_open : IsOpenImmersion (infinityBranchChart K) := by
  let : IsIso (sourceFlip K) := (sourceFlipIso K).isIso_hom
  dsimp only [infinityBranchChart]
  infer_instance

open scoped WP.Geometry.ProjectiveNormalization

def chartSwap : pullback (comparison K) (branchChartEmbedding K) ⟶
    pullback (comparison K) (infinityBranchChart K) :=
  pullback.map _ _ _ _ (normalizerFlip K) (𝟙 _) (sourceFlip K)
    (normalizerFlip_comparison K).symm (by simp [infinityBranchChart])

scoped instance chartSwap_isIso : IsIso (chartSwap K) := by
  let : IsIso (normalizerFlip K) := (normalizerFlipIso K).isIso_hom
  let : IsIso (sourceFlip K) := (sourceFlipIso K).isIso_hom
  dsimp only [chartSwap]
  infer_instance

@[reassoc] theorem chartSwap_snd : chartSwap K ≫
    pullback.snd (comparison K) (infinityBranchChart K) =
      pullback.snd (comparison K) (branchChartEmbedding K) := by
  unfold chartSwap
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

scoped instance infinityChartPullback_isIso :
    IsIso (pullback.snd (comparison K) (infinityBranchChart K)) := by
  let : IsIso (chartSwap K ≫ pullback.snd (comparison K) (infinityBranchChart K)) := by
    rw [chartSwap_snd]
    infer_instance
  exact IsIso.of_isIso_comp_left (chartSwap K) _

@[reassoc] theorem mainChart_inl :
    Spec.map (CommRingCat.ofHom (RingHom.fst K[X] K[X])) ≫ branchChartEmbedding K =
      lineChartEmbedding K ≫ (coprod.inl : projectiveLine K ⟶ Source K) := by
  rw [branchChartEmbedding, ← coprodSpec_inl, Category.assoc,
    IsIso.hom_inv_id_assoc, coprod.inl_map]

@[reassoc] theorem mainChart_inr :
    Spec.map (CommRingCat.ofHom (RingHom.snd K[X] K[X])) ≫ branchChartEmbedding K =
      lineChartEmbedding K ≫ (coprod.inr : projectiveLine K ⟶ Source K) := by
  rw [branchChartEmbedding, ← coprodSpec_inr, Category.assoc,
    IsIso.hom_inv_id_assoc, coprod.inr_map]

@[reassoc] theorem infinityChart_inl :
    Spec.map (CommRingCat.ofHom (RingHom.fst K[X] K[X])) ≫ infinityBranchChart K =
      alternateChartEmbedding K ≫ (coprod.inl : projectiveLine K ⟶ Source K) := by
  rw [infinityBranchChart, ← Category.assoc, mainChart_inl, Category.assoc,
    sourceFlip, coprod.inl_map, ← Category.assoc]
  rfl

@[reassoc] theorem infinityChart_inr :
    Spec.map (CommRingCat.ofHom (RingHom.snd K[X] K[X])) ≫ infinityBranchChart K =
      alternateChartEmbedding K ≫ (coprod.inr : projectiveLine K ⟶ Source K) := by
  rw [infinityBranchChart, ← Category.assoc, mainChart_inr, Category.assoc,
    sourceFlip, coprod.inr_map, ← Category.assoc]
  rfl

theorem charts_jointly_surjective (y : Source K) :
    (∃ q, branchChartEmbedding K q = y) ∨ ∃ q, infinityBranchChart K q = y := by
  obtain ⟨y | y, rfl⟩ := (coprodMk (projectiveLine K) (projectiveLine K)).surjective y
  · rw [coprodMk_inl]
    rcases line_affineChart_cover K y with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      refine ⟨Spec.map (CommRingCat.ofHom (RingHom.fst K[X] K[X])) q, ?_⟩
      rw [← Scheme.Hom.comp_apply, mainChart_inl, Scheme.Hom.comp_apply, hq]
    · right
      refine ⟨Spec.map (CommRingCat.ofHom (RingHom.fst K[X] K[X])) q, ?_⟩
      rw [← Scheme.Hom.comp_apply, infinityChart_inl, Scheme.Hom.comp_apply, hq]
  · rw [coprodMk_inr]
    rcases line_affineChart_cover K y with ⟨q, hq⟩ | ⟨q, hq⟩
    · left
      refine ⟨Spec.map (CommRingCat.ofHom (RingHom.snd K[X] K[X])) q, ?_⟩
      rw [← Scheme.Hom.comp_apply, mainChart_inr, Scheme.Hom.comp_apply, hq]
    · right
      refine ⟨Spec.map (CommRingCat.ofHom (RingHom.snd K[X] K[X])) q, ?_⟩
      rw [← Scheme.Hom.comp_apply, infinityChart_inr, Scheme.Hom.comp_apply, hq]

def comparisonChartCover : (Source K).OpenCover where
  I₀ := Bool
  X _ := Spec (CommRingCat.of (BranchProduct K))
  f b := if b then infinityBranchChart K else branchChartEmbedding K
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, ?_⟩
    · intro y
      rcases charts_jointly_surjective K y with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨false, q, hq⟩
      · exact ⟨true, q, hq⟩
    · intro b
      cases b <;> dsimp <;> infer_instance

end WP.Geometry.ProjectiveNormalization
