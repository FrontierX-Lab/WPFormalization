import Papers.WP.Proof.Geometry.Node.ProjectiveZeroComparison
import Papers.WP.Proof.Geometry.Node.NodeBaseChangeScheme

/-! The actual Z specialization is precisely the old affine node quotient.
The genuine affine zero-fibre pullback is reused with both projections. -/
noncomputable section
namespace WP.Geometry.ProjectiveZeroFiber
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveNode
open scoped WP.Geometry.NodeBaseChange
variable (K : Type*) [Field K]

def zSpecializationK : ProjectiveSmoothing.ChartRing K →ₐ[K] ProjectiveNode.ChartRing K where
  __ := chartSpecialization K 2
  commutes' c := by
    change chartSpecialization K 2 (familyChartGround K 2 (C c)) = specialChartGround K 2 c
    simpa only [NodeAlgebra.atOrigin_apply, Polynomial.coeff_C_zero] using
      chartSpecialization_ground K 2 (C c)

theorem zSpecialization_coordinate (i : Fin 3) :
    chartSpecialization K 2 (ProjectiveSmoothing.chartCoordinate K i) =
      ProjectiveNode.chartCoordinate K i := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (specialization K (ProjectiveSmoothing.variableClass K i))
    ⟨specialization K (ProjectiveSmoothing.variableClass K 2 ^ 1), _⟩ = _
  simp only [map_pow, specialization_variable]
  rfl

theorem zSpecialization_quotient :
    (ProjectiveNode.chartNodeEquiv K).toRingHom.comp (chartSpecialization K 2) =
      (Ideal.Quotient.mk (NodeAlgebra.nodeIdeal K)).comp
        (ProjectiveSmoothing.chartAffineEquiv K).toRingHom := by
  let e := (ProjectiveSmoothing.chartAffineEquiv K).restrictScalars K
  let h : K[X][Y] →ₐ[K] NodeAlgebra.CoordinateRing K :=
    ((ProjectiveNode.chartNodeEquiv K).toAlgHom.comp (zSpecializationK K)).comp e.symm.toAlgHom
  have hx : e.symm (NodeAlgebra.innerX K) = ProjectiveSmoothing.chartCoordinate K 0 := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (ProjectiveSmoothing.chartAffineEquiv_x K).symm
  have hy : e.symm (NodeAlgebra.outerY K) = ProjectiveSmoothing.chartCoordinate K 1 := by
    apply e.injective
    rw [AlgEquiv.apply_symm_apply]
    exact (ProjectiveSmoothing.chartAffineEquiv_y K).symm
  have hh : h = Ideal.Quotient.mkₐ K (NodeAlgebra.nodeIdeal K) := by
    apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext'
    · apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro c
        change h (algebraMap K K[X][Y] c) = algebraMap K (NodeAlgebra.CoordinateRing K) c
        exact h.commutes c
      · change ProjectiveNode.chartNodeEquiv K
          (zSpecializationK K (e.symm (NodeAlgebra.innerX K))) = NodeAlgebra.xClass K
        rw [hx]
        change ProjectiveNode.chartNodeEquiv K
          (chartSpecialization K 2 (ProjectiveSmoothing.chartCoordinate K 0)) = _
        rw [zSpecialization_coordinate, ProjectiveNode.chartNodeEquiv_x]
    · change ProjectiveNode.chartNodeEquiv K
        (zSpecializationK K (e.symm (NodeAlgebra.outerY K))) = NodeAlgebra.yClass K
      rw [hy]
      change ProjectiveNode.chartNodeEquiv K
        (chartSpecialization K 2 (ProjectiveSmoothing.chartCoordinate K 1)) = _
      rw [zSpecialization_coordinate, ProjectiveNode.chartNodeEquiv_y]
  apply RingHom.ext
  intro a
  have ha := AlgHom.congr_fun hh (e a)
  change ProjectiveNode.chartNodeEquiv K (chartSpecialization K 2 (e.symm (e a))) =
    Ideal.Quotient.mk (NodeAlgebra.nodeIdeal K) (e a) at ha
  rw [AlgEquiv.symm_apply_apply] at ha
  exact ha

def familyZEmbedding : Spec (CommRingCat.of K[X][Y]) ⟶ ProjectiveSmoothing.totalScheme K :=
  (ProjectiveSmoothing.zChartAffineIso K).inv ≫ (ProjectiveSmoothing.zChart K).ι

scoped instance familyZEmbedding_open : IsOpenImmersion (familyZEmbedding K) := by
  dsimp only [familyZEmbedding]
  infer_instance

@[reassoc] theorem familyZEmbedding_base : familyZEmbedding K ≫
    ProjectiveSmoothing.structureMorphism K = NodeSmoothing.smoothingMorphism K :=
  ProjectiveSmoothing.zChartAffineIso_base K

def nodeQuotientMorphism : Spec (CommRingCat.of (NodeAlgebra.CoordinateRing K)) ⟶
    Spec (CommRingCat.of K[X][Y]) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (NodeAlgebra.nodeIdeal K)))

def nodeGround : Spec (CommRingCat.of (NodeAlgebra.CoordinateRing K)) ⟶
    Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (NodeAlgebra.CoordinateRing K)))

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem specialization_on_nodeChart :
    ProjectiveNode.nodeChartEmbedding K ≫ specializationMorphism K =
      nodeQuotientMorphism K ≫ familyZEmbedding K := by
  change (Spec.map (CommRingCat.ofHom (ProjectiveNode.chartNodeEquiv K).toRingHom) ≫
    Proj.awayι (ProjectiveNode.grading K) (ProjectiveNode.variableClass K 2)
      (ProjectiveNode.variableClass_degree_one K 2) Nat.zero_lt_one) ≫ _ =
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (NodeAlgebra.nodeIdeal K))) ≫
      (Spec.map (CommRingCat.ofHom (ProjectiveSmoothing.chartAffineEquiv K).toRingHom) ≫
        Proj.awayι (ProjectiveSmoothing.grading K) (ProjectiveSmoothing.variableClass K 2)
          (ProjectiveSmoothing.variableClass_degree_one K 2) Nat.zero_lt_one)
  rw [Category.assoc, chartSpecialization_square, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  exact zSpecialization_quotient K

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem affineZero_isPullback : IsPullback (nodeQuotientMorphism K) (nodeGround K)
    (NodeSmoothing.smoothingMorphism K) (zeroPoint K) := by
  have hfst : (NodeBaseChange.schemeZeroFiberNodeIso K).inv ≫
      pullback.fst (NodeSmoothing.smoothingMorphism K) (zeroPoint K) =
      nodeQuotientMorphism K := NodeBaseChange.schemeZeroFiberNodeIso_inv_fst K
  have hsnd : (NodeBaseChange.schemeZeroFiberNodeIso K).inv ≫
      pullback.snd (NodeSmoothing.smoothingMorphism K) (zeroPoint K) = nodeGround K :=
    NodeBaseChange.schemeZeroFiberNodeIso_inv_snd K
  apply IsPullback.of_iso_pullback _ (NodeBaseChange.schemeZeroFiberNodeIso K).symm hfst hsnd
  constructor
  change nodeQuotientMorphism K ≫ NodeSmoothing.smoothingMorphism K =
    nodeGround K ≫ zeroPoint K
  rw [← hfst, ← hsnd]
  simp only [Category.assoc, pullback.condition]

end WP.Geometry.ProjectiveZeroFiber
