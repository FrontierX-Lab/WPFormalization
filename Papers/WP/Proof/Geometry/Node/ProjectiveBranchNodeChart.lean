import Papers.WP.Proof.Geometry.Node.ProjectiveBranchCover
import Papers.WP.Proof.Geometry.Node.ProjectiveIntersectionComparison
import Papers.WP.Proof.Geometry.Node.NodeBranchFiniteScheme
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! The true Z-node chart pullback of the global two-P¹ map is the old
Spec(K[T]×K[T]), with the unchanged old finite branch morphism. -/
noncomputable section
namespace WP.Geometry.ProjectiveBranchCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NodeIntersection

variable (K : Type*) [CommRing K] [IsDomain K]

def branchChartEmbedding : Spec (CommRingCat.of (NodeBranchFinite.BranchProduct K)) ⟶ Source K :=
  inv (coprodSpec K[X] K[X]) ≫ coprod.map (lineChartEmbedding K) (lineChartEmbedding K)

theorem branchChartEmbedding_open : IsOpenImmersion (branchChartEmbedding K) := by
  dsimp only [branchChartEmbedding]
  infer_instance

scoped instance branchChartOpen : IsOpenImmersion (branchChartEmbedding K) :=
  branchChartEmbedding_open K
open scoped WP.Geometry.ProjectiveBranchCover

private theorem chartCoproduct_square :
    coprod.map (lineChartEmbedding K) (lineChartEmbedding K) ≫ coverMorphism K =
      coprodSpec K[X] K[X] ≫ NodeBranchFinite.branchMorphism K ≫
        ProjectiveNode.nodeChartEmbedding K := by
  apply coprod.hom_ext
  · rw [coprod.inl_map_assoc, inl_cover, coprodSpec_inl_assoc]
    change lineChartEmbedding K ≫ componentMorphism K false =
      NodeBranchFinite.leftBranchMorphism K ≫ NodeBranchFinite.branchMorphism K ≫
        ProjectiveNode.nodeChartEmbedding K
    rw [← Category.assoc, NodeBranchFinite.leftBranchMorphism_comp]
    exact componentMorphism_affineBranch K false
  · rw [coprod.inr_map_assoc, inr_cover, coprodSpec_inr_assoc]
    change lineChartEmbedding K ≫ componentMorphism K true =
      NodeBranchFinite.rightBranchMorphism K ≫ NodeBranchFinite.branchMorphism K ≫
        ProjectiveNode.nodeChartEmbedding K
    rw [← Category.assoc, NodeBranchFinite.rightBranchMorphism_comp]
    exact componentMorphism_affineBranch K true

theorem branchChart_square : branchChartEmbedding K ≫ coverMorphism K =
    NodeBranchFinite.branchMorphism K ≫ ProjectiveNode.nodeChartEmbedding K := by
  rw [branchChartEmbedding, Category.assoc, chartCoproduct_square, IsIso.inv_hom_id_assoc]

private theorem range_fst_of_cartesian {P X Y Z : Scheme} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (H : IsPullback a b f g) : Set.range a = f ⁻¹' Set.range g := by
  have hs : Function.Surjective H.isoPullback.hom := H.isoPullback.hom.homeomorph.surjective
  rw [← H.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr hs, Set.image_univ]
  exact Scheme.Pullback.range_fst f g

theorem branchChart_preimage : coverMorphism K ⁻¹ᵁ ProjectiveNode.zChart K =
    (branchChartEmbedding K).opensRange := by
  let : IsOpenImmersion (branchChartEmbedding K) := branchChartEmbedding_open K
  change _ = (inv (coprodSpec K[X] K[X]) ≫
    coprod.map (lineChartEmbedding K) (lineChartEmbedding K)).opensRange
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  have hl := (range_fst_of_cartesian
    (isPullback_inl_inl_coprodMap (lineChartEmbedding K) (lineChartEmbedding K))).symm
  have hr := (range_fst_of_cartesian
    (isPullback_inr_inr_coprodMap (lineChartEmbedding K) (lineChartEmbedding K))).symm
  apply TopologicalSpace.Opens.ext
  ext p
  obtain ⟨p | p, rfl⟩ := (coprodMk (projectiveLine K) (projectiveLine K)).surjective p
  · rw [coprodMk_inl]
    change coverMorphism K ((coprod.inl : projectiveLine K ⟶ Source K) p) ∈
      ProjectiveNode.zChart K ↔
      (coprod.inl : projectiveLine K ⟶ Source K) p ∈
        Set.range (coprod.map (lineChartEmbedding K) (lineChartEmbedding K))
    rw [← Scheme.Hom.comp_apply, inl_cover]
    change p ∈ (componentMorphism K false ⁻¹ᵁ ProjectiveNode.zChart K) ↔
      p ∈ (coprod.inl : projectiveLine K ⟶ Source K) ⁻¹'
        Set.range (coprod.map (lineChartEmbedding K) (lineChartEmbedding K))
    rw [NodeIntersection.component_preimage_z, hl, NodeIntersection.lineChartEmbedding_range]
    rfl
  · rw [coprodMk_inr]
    change coverMorphism K ((coprod.inr : projectiveLine K ⟶ Source K) p) ∈
      ProjectiveNode.zChart K ↔
      (coprod.inr : projectiveLine K ⟶ Source K) p ∈
        Set.range (coprod.map (lineChartEmbedding K) (lineChartEmbedding K))
    rw [← Scheme.Hom.comp_apply, inr_cover]
    change p ∈ (componentMorphism K true ⁻¹ᵁ ProjectiveNode.zChart K) ↔
      p ∈ (coprod.inr : projectiveLine K ⟶ Source K) ⁻¹'
        Set.range (coprod.map (lineChartEmbedding K) (lineChartEmbedding K))
    rw [NodeIntersection.component_preimage_z, hr, NodeIntersection.lineChartEmbedding_range]
    rfl

theorem branchChart_isPullback :
    IsPullback (NodeBranchFinite.branchMorphism K) (branchChartEmbedding K)
      (ProjectiveNode.nodeChartEmbedding K) (coverMorphism K) := by
  let : IsOpenImmersion (branchChartEmbedding K) := branchChartEmbedding_open K
  apply IsOpenImmersion.isPullback _ _ _ _ (branchChart_square K)
  have h : (ProjectiveNode.nodeChartEmbedding K).opensRange = ProjectiveNode.zChart K := by
    change (((ProjectiveNode.zChartNodeIso K).inv ≫ (ProjectiveNode.zChart K).ι).opensRange) = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
  rw [h]
  exact branchChart_preimage K

abbrev NodeChartPullback := pullback (coverMorphism K) (ProjectiveNode.nodeChartEmbedding K)

def nodeChartPullbackIso : NodeChartPullback K ≅
    Spec (CommRingCat.of (NodeBranchFinite.BranchProduct K)) :=
  (branchChart_isPullback K).flip.isoPullback.symm

theorem nodeChartPullbackIso_inv_fst : (nodeChartPullbackIso K).inv ≫
    pullback.fst (coverMorphism K) (ProjectiveNode.nodeChartEmbedding K) = branchChartEmbedding K :=
  (branchChart_isPullback K).flip.isoPullback_hom_fst

theorem nodeChartPullbackIso_inv_snd : (nodeChartPullbackIso K).inv ≫
    pullback.snd (coverMorphism K) (ProjectiveNode.nodeChartEmbedding K) =
      NodeBranchFinite.branchMorphism K := (branchChart_isPullback K).flip.isoPullback_hom_snd

theorem nodeChartPullback_ground : (nodeChartPullbackIso K).inv ≫
    pullback.snd (coverMorphism K) (ProjectiveNode.nodeChartEmbedding K) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (NodeAlgebra.CoordinateRing K))) =
        Spec.map (CommRingCat.ofHom (algebraMap K (NodeBranchFinite.BranchProduct K))) := by
  rw [← Category.assoc, nodeChartPullbackIso_inv_snd, NodeBranchFinite.branchMorphism,
    ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (NodeBranchFinite.branchInclusion K).commutes

theorem nodeChartPullback_globalGround : (nodeChartPullbackIso K).inv ≫
    pullback.fst (coverMorphism K) (ProjectiveNode.nodeChartEmbedding K) ≫ groundMorphism K =
      Spec.map (CommRingCat.ofHom (algebraMap K (NodeBranchFinite.BranchProduct K))) := by
  rw [← Category.assoc, nodeChartPullbackIso_inv_fst, groundMorphism, ← Category.assoc,
    branchChart_square, Category.assoc, ProjectiveNode.nodeChartEmbedding_base]
  rw [← nodeChartPullbackIso_inv_snd]
  exact nodeChartPullback_ground K

end WP.Geometry.ProjectiveBranchCover
