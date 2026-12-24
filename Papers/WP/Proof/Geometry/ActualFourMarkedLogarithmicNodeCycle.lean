import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNodeIdeal
import Papers.WP.Proof.Geometry.ActualGlobalBoundaryFibreIdentifications
import Papers.WP.Proof.Geometry.Node.NativeExtLocalizationWholeMaps
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteClosedSubschemeCycle

/-! The rational point cut out by the original marked-Z node ideal maps
to the actual four-marked parameter origin and contributes degree one. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.AlgebraicGeometry
open WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole
open WP.Geometry.GlobalFourMarked WP.Geometry.GlobalBoundary
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.ProjectiveZeroMarkedPoints
open scoped Polynomial.Bivariate

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private def markedNodeBaseEvaluation : markedBaseRing K →+* K :=
  IsLocalization.Away.lift (X - 1 : Polynomial K) (g := evalRingHom 0) (by simp)

private theorem markedZNodeEvaluation_constants (a : K) :
    markedZNodeEvaluation K (algebraMap K[X][Y] (markedZRing K) (C (C a))) = a := by
  unfold markedZNodeEvaluation
  rw [IsLocalization.Away.lift_eq]
  change evalRingHom (0 : K) (evalRingHom (0 : K[X]) (C (C a))) = a
  simp

private theorem markedZNodeEvaluation_zGround :
    (markedZNodeEvaluation K).comp (zGround K) = markedNodeBaseEvaluation K := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X - 1 : Polynomial K))
  rw [markedNodeBaseEvaluation, IsLocalization.Away.lift_comp]
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    change markedZNodeEvaluation K
      (zGround K (algebraMap (Polynomial K) (markedBaseRing K) (C a))) = _
    calc
      _ = a := by
        rw [zGround_algebraMap, show NodeSmoothing.parameterMap K (C a) = C (C a) by
          simp [NodeSmoothing.parameterMap], markedZNodeEvaluation_constants]
      _ = eval (0 : K) (C a) := eval_C.symm
  · change markedZNodeEvaluation K (zGround K (markedParameter K)) = evalRingHom (0 : K) X
    have hx : markedZNodeEvaluation K (zCoordinate K 0) = 0 := by
      apply RingHom.mem_ker.mp
      rw [markedZNodeEvaluation_ker]
      exact Ideal.subset_span (Set.mem_insert _ _)
    calc
      _ = 0 := by rw [zGround_parameter, map_mul, hx, zero_mul]
      _ = eval (0 : K) X := eval_X.symm

private theorem markedNodeBaseEvaluation_origin :
    Spec.map (CommRingCat.ofHom (markedNodeBaseEvaluation K)) ≫ (markedBaseIso K).inv =
      zeroOpenBase K := by
  apply (cancel_mono (ProjectiveMarkedSmoothing.baseEmbedding K)).mp
  rw [Category.assoc, markedBaseIso_inv_base, zeroOpenBase_embedding, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
    ((markedNodeBaseEvaluation K).comp (algebraMap (Polynomial K) (markedBaseRing K)))) =
      Spec.map (CommRingCat.ofHom (NodeAlgebra.atOrigin K).toRingHom)
  congr 1
  apply CommRingCat.hom_ext
  rw [markedNodeBaseEvaluation, IsLocalization.Away.lift_comp, origin_evaluation]
  apply RingHom.ext
  intro p
  simp

/-- The simultaneous zero-coordinate point in the original Z chart,
included in the actual glued four-marked family. -/
def globalFourMarkedLogNode : Spec (CommRingCat.of K) ⟶ Total K :=
  Spec.map (CommRingCat.ofHom (markedZNodeEvaluation K)) ≫ nativeChart K 2 ≫ localInclusion K 0

/-- The actual node lies over the original zero parameter in the global
four-marked base. -/
theorem globalFourMarkedLogNode_projection :
    globalFourMarkedLogNode K ≫ projection K = affinePoint K 0 := by
  have hp :
      (Spec.map (CommRingCat.ofHom (markedZNodeEvaluation K)) ≫ nativeChart K 2) ≫
        ProjectiveMarkedSmoothing.structureMorphism K = zeroOpenBase K := by
    apply (cancel_mono (markedBaseIso K).hom).mp
    have hg := nativeGround_triangle K (2 : Fin 3)
    have hz :
        zeroOpenBase K ≫ (markedBaseIso K).hom = Spec.map (CommRingCat.ofHom
          (markedNodeBaseEvaluation K)) := by
      rw [← markedNodeBaseEvaluation_origin, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hz, Category.assoc, Category.assoc]
    change Spec.map (CommRingCat.ofHom (markedZNodeEvaluation K)) ≫
      nativeChart K 2 ≫ familyGroundMorphism K = _
    rw [hg, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((markedZNodeEvaluation K).comp (zGround K))) = _
    rw [markedZNodeEvaluation_zGround]
  calc
    _ = ((Spec.map (CommRingCat.ofHom (markedZNodeEvaluation K)) ≫ nativeChart K 2) ≫
        ProjectiveMarkedSmoothing.structureMorphism K) ≫ ThreePatchBase.openPatch K 0 := by
      simp only [globalFourMarkedLogNode, Category.assoc, local_triangle]
    _ = _ := by
      rw [hp]
      exact zeroOpenBase_patch K 0

private abbrev totalGround := projection K ≫ lineStructureMorphism K

private instance totalGround_proper : IsProper (totalGround K) := by
  let : IsProper (projection K) := projection_proper K
  let : IsProper (lineStructureMorphism K) := ProjectiveLineRigidity.lineStructure_proper K
  exact inferInstanceAs (IsProper (projection K ≫ lineStructureMorphism K))

private theorem globalFourMarkedLogNode_ground :
    globalFourMarkedLogNode K ≫ totalGround K = 𝟙 _ := by
  rw [totalGround, ← Category.assoc, globalFourMarkedLogNode_projection]
  change (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom) ≫
    linePolynomialChart K false) ≫ lineStructureMorphism K = 𝟙 _
  rw [Category.assoc, linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Polynomial.aeval (0 : K)).commutes))

private instance globalFourMarkedLogNode_closed :
    IsClosedImmersion (globalFourMarkedLogNode K) := by
  have : IsClosedImmersion (globalFourMarkedLogNode K ≫ totalGround K) := by
    rw [globalFourMarkedLogNode_ground]
    infer_instance
  exact IsClosedImmersion.of_comp (globalFourMarkedLogNode K) (totalGround K)

private instance globalFourMarkedLogNode_finite :
    IsFinite (globalFourMarkedLogNode K ≫ totalGround K) := by
  rw [globalFourMarkedLogNode_ground]
  infer_instance

private instance globalFourMarkedLogNode_flat :
    Flat (globalFourMarkedLogNode K ≫ totalGround K) := by
  rw [globalFourMarkedLogNode_ground]
  infer_instance

/-- The finite closed scheme at the actual zero-coordinate node, with its
original scheme-theoretic multiplicity. -/
def globalFourMarkedLogNodeCycle : AlgebraicCycle (Total K) ℤ :=
  actualFiniteClosedSubschemeCycle (globalFourMarkedLogNode K) (totalGround K)

/-- The zero-cycle of that actual node has degree one after proper pushforward
along the original four-marked family. -/
theorem globalFourMarkedLogNodeCycle_projection_degree :
    letI : IsProper (projection K) := projection_proper K
    letI : IsProper (lineStructureMorphism K) := ProjectiveLineRigidity.lineStructure_proper K
    actualProperCycleDegree (lineStructureMorphism K)
      (actualProperCyclePushforward (projection K) (globalFourMarkedLogNodeCycle K)) = 1 := by
  let : IsProper (projection K) := projection_proper K
  let : IsProper (lineStructureMorphism K) := ProjectiveLineRigidity.lineStructure_proper K
  rw [actualProperCycleDegree_pushforward]
  change actualProperCycleDegree (totalGround K)
    (actualFiniteClosedSubschemeCycle (globalFourMarkedLogNode K) (totalGround K)) = 1
  rw [actualFiniteClosedSubschemeCycle_degree _ _ default, globalFourMarkedLogNode_ground]
  have h : Scheme.Hom.finrank (𝟙 (Spec (CommRingCat.of K))) = 1 :=
    Scheme.Hom.finrank_eq_one_of_isIso _
  simp only [h, Pi.one_apply, Nat.cast_one]

end WP.Geometry.GlobalConormal
