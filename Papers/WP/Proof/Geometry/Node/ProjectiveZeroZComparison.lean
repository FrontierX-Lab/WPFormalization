import Papers.WP.Proof.Geometry.Node.ProjectiveZeroZSquare

/-! The literal categorical projective zero fibre has the true affine node
as its Z-open. The canonical comparison is an isomorphism on that actual
open only; no global zero-fibre isomorphism is asserted. -/
noncomputable section
namespace WP.Geometry.ProjectiveZeroFiber
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveNode
variable (K : Type*) [Field K]

open scoped WP.Geometry.ProjectiveZeroFiber

scoped instance specialNodeChart_open : IsOpenImmersion (ProjectiveNode.nodeChartEmbedding K) :=
  ProjectiveNode.nodeChartEmbedding_isOpenImmersion K
open scoped WP.Geometry.ProjectiveZeroFiber

def nodeIntoFiber : Spec (CommRingCat.of (NodeAlgebra.CoordinateRing K)) ⟶ ZeroFiber K :=
  ProjectiveNode.nodeChartEmbedding K ≫ comparison K

@[reassoc] theorem nodeIntoFiber_fst : nodeIntoFiber K ≫
    pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) =
      nodeQuotientMorphism K ≫ familyZEmbedding K := by
  rw [nodeIntoFiber, Category.assoc, comparison_fst, specialization_on_nodeChart]

@[reassoc] theorem nodeIntoFiber_snd : nodeIntoFiber K ≫
    pullback.snd (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) = nodeGround K := by
  rw [nodeIntoFiber, Category.assoc, comparison_snd]
  exact ProjectiveNode.nodeChartEmbedding_base K

theorem nodeFiberChart_isPullback : IsPullback (nodeQuotientMorphism K) (nodeIntoFiber K)
    (familyZEmbedding K)
    (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K)) := by
  apply (IsPullback.paste_vert_iff (IsPullback.of_hasPullback
    (ProjectiveSmoothing.structureMorphism K) (zeroPoint K)) (nodeIntoFiber_fst K).symm).mp
  rw [nodeIntoFiber_snd, familyZEmbedding_base]
  exact affineZero_isPullback K

abbrev FiberZChart := pullback
  (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K)) (familyZEmbedding K)

def fiberZNodeIso : FiberZChart K ≅ Spec (CommRingCat.of (NodeAlgebra.CoordinateRing K)) :=
  (nodeFiberChart_isPullback K).flip.isoPullback.symm

@[reassoc] theorem fiberZNodeIso_inv_fst : (fiberZNodeIso K).inv ≫
    pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyZEmbedding K) = nodeIntoFiber K :=
  (nodeFiberChart_isPullback K).flip.isoPullback_hom_fst

@[reassoc] theorem fiberZNodeIso_inv_snd : (fiberZNodeIso K).inv ≫
    pullback.snd (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyZEmbedding K) = nodeQuotientMorphism K :=
  (nodeFiberChart_isPullback K).flip.isoPullback_hom_snd

@[reassoc] theorem fiberZNodeIso_inv_ground : (fiberZNodeIso K).inv ≫
    pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyZEmbedding K) ≫
        pullback.snd (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) = nodeGround K := by
  rw [fiberZNodeIso_inv_fst_assoc, nodeIntoFiber_snd]

@[reassoc] theorem fiberZNodeIso_inv_base : (fiberZNodeIso K).inv ≫
    pullback.snd (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyZEmbedding K) ≫
        Spec.map (CommRingCat.ofHom (NodeSmoothing.parameterMap K).toRingHom) =
          nodeGround K ≫ zeroPoint K := by
  rw [fiberZNodeIso_inv_snd_assoc]
  exact (affineZero_isPullback K).w

def fiberZOpen : (ZeroFiber K).Opens :=
  pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K) ⁻¹ᵁ
    ProjectiveSmoothing.zChart K

theorem familyZEmbedding_range : (familyZEmbedding K).opensRange =
    ProjectiveSmoothing.zChart K := by
  change (((ProjectiveSmoothing.zChartAffineIso K).inv ≫
    (ProjectiveSmoothing.zChart K).ι).opensRange) = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

theorem specialNodeChart_range : (ProjectiveNode.nodeChartEmbedding K).opensRange =
    ProjectiveNode.zChart K := by
  change (((ProjectiveNode.zChartNodeIso K).inv ≫ (ProjectiveNode.zChart K).ι).opensRange) = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

theorem fiberZChart_range :
    (pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyZEmbedding K)).opensRange = fiberZOpen K := by
  rw [Scheme.Hom.opensRange_pullbackFst, familyZEmbedding_range]
  rfl

theorem specialization_preimage_z : specializationMorphism K ⁻¹ᵁ ProjectiveSmoothing.zChart K =
    ProjectiveNode.zChart K := by
  change Proj.map (specializationGraded K) (specialization_relevant K) ⁻¹ᵁ
    Proj.basicOpen (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K 2) = _
  rw [Proj.map_preimage_basicOpen]
  change Proj.basicOpen (ProjectiveNode.grading K)
    (specialization K (ProjectiveSmoothing.variableClass K 2)) = _
  rw [specialization_variable]
  rfl

theorem comparison_preimage_z : comparison K ⁻¹ᵁ fiberZOpen K = ProjectiveNode.zChart K := by
  rw [fiberZOpen, ← Scheme.Hom.comp_preimage, comparison_fst, specialization_preimage_z]

theorem comparisonZ_isPullback : IsPullback (ProjectiveNode.nodeChartEmbedding K)
    (fiberZNodeIso K).inv (comparison K)
    (pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
      (familyZEmbedding K)) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _
    (by rw [fiberZNodeIso_inv_fst]; rfl)
  rw [fiberZChart_range, comparison_preimage_z, specialNodeChart_range]

def comparisonOnZ :
    pullback (comparison K)
      (pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
        (familyZEmbedding K)) ⟶ FiberZChart K :=
  pullback.snd _ _

theorem comparisonOnZ_isIso : IsIso (comparisonOnZ K) := by
  dsimp only [comparisonOnZ]
  rw [← (comparisonZ_isPullback K).isoPullback_inv_snd]
  infer_instance

theorem comparison_restrict_z_isIso : IsIso (comparison K ∣_ fiberZOpen K) := by
  have h : (MorphismProperty.isomorphisms Scheme)
      (comparison K ∣_ (pullback.fst
        (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
          (familyZEmbedding K)).opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (morphismRestrictOpensRange (comparison K)
        (pullback.fst (pullback.fst (ProjectiveSmoothing.structureMorphism K) (zeroPoint K))
          (familyZEmbedding K)))).mpr (comparisonOnZ_isIso K)
  rw [fiberZChart_range] at h
  exact h

def complexFiberZNodeIso : FiberZChart ℂ ≅ Spec (CommRingCat.of NodeAlgebra.ComplexNodeRing) :=
  fiberZNodeIso ℂ

theorem complexComparison_restrict_z_isIso : IsIso (comparison ℂ ∣_ fiberZOpen ℂ) :=
  comparison_restrict_z_isIso ℂ

end WP.Geometry.ProjectiveZeroFiber
