import Papers.WP.Proof.Geometry.Node.ProjectiveNodeMarkedComponentLifts

/-! The actual component lifts preserve K and the actual common scheme node.
The node is transported through the genuine categorical intersection Spec K,
whose endomorphism is identity by the ground triangle. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ZeroMarkedRigidity
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents ProjectiveLineSpecialPoints ProjectiveZeroMarkedPoints
open NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

@[reassoc] theorem component_ground (b : Bool) : componentMorphism K b ≫
    ProjectiveNode.structureMorphism K = lineStructureMorphism K := by
  apply (lineTwoChartCover K).hom_ext
  intro a
  change Bool at a
  change linePolynomialChart K a ≫ (componentMorphism K b ≫ _) =
    linePolynomialChart K a ≫ lineStructureMorphism K
  rw [linePolynomialChart_ground]
  cases a
  · change lineChartEmbedding K ≫ componentMorphism K b ≫ _ = _
    rw [← Category.assoc, componentMorphism_affineBranch, Category.assoc,
      ProjectiveNode.nodeChartEmbedding_base, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (selectedBranch K b).commutes r
  · change ProjectiveLineInfinity.embedding K ≫ componentMorphism K b ≫ _ = _
    rw [← Category.assoc, ProjectiveComponentSpecialPoints.infinityEmbedding_component,
      ProjectiveZeroFiber.specialInfinityEmbedding_base]
    rfl

@[reassoc] theorem origin_ground : NodeIntersection.projectiveOrigin K ≫ lineStructureMorphism K = 𝟙 _ := by
  rw [← component_ground K false, ← Category.assoc, NodeIntersection.projectiveOrigin_to_node]
  exact ProjectiveNormalizationMarkedPoints.nodeSection_ground K

variable (e : ProjectiveNode.conic K ≅ ProjectiveNode.conic K)
  (hinf : ∀ b : Bool, conicMark K (infinityLabel b) ≫ e.hom = conicMark K (infinityLabel b))

@[reassoc] theorem branchIso_ground
    (hK : e.hom ≫ ProjectiveNode.structureMorphism K = ProjectiveNode.structureMorphism K)
    (b : Bool) : (branchIso K e hinf b).hom ≫ lineStructureMorphism K = lineStructureMorphism K := by
  rw [← component_ground K b, branchIso_hom_fac_assoc, hK]

theorem transported_origins_square :
    (NodeIntersection.projectiveOrigin K ≫ (branchIso K e hinf false).hom) ≫ componentMorphism K false =
      (NodeIntersection.projectiveOrigin K ≫ (branchIso K e hinf true).hom) ≫ componentMorphism K true := by
  rw [Category.assoc, branchIso_hom_fac, ← Category.assoc, NodeIntersection.projectiveOrigin_to_node]
  rw [Category.assoc, branchIso_hom_fac, ← Category.assoc, NodeIntersection.projectiveOrigin_to_node]

def nodeTransport : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) :=
  (NodeIntersection.global_isPullback K).lift
    (NodeIntersection.projectiveOrigin K ≫ (branchIso K e hinf false).hom)
    (NodeIntersection.projectiveOrigin K ≫ (branchIso K e hinf true).hom)
    (transported_origins_square K e hinf)

@[reassoc] theorem nodeTransport_fst : nodeTransport K e hinf ≫ NodeIntersection.projectiveOrigin K =
    NodeIntersection.projectiveOrigin K ≫ (branchIso K e hinf false).hom :=
  (NodeIntersection.global_isPullback K).lift_fst _ _ _

@[reassoc] theorem nodeTransport_snd : nodeTransport K e hinf ≫ NodeIntersection.projectiveOrigin K =
    NodeIntersection.projectiveOrigin K ≫ (branchIso K e hinf true).hom :=
  (NodeIntersection.global_isPullback K).lift_snd _ _ _

theorem nodeTransport_eq_id
    (hK : e.hom ≫ ProjectiveNode.structureMorphism K = ProjectiveNode.structureMorphism K) :
    nodeTransport K e hinf = 𝟙 _ := by
  have h := nodeTransport_fst_assoc K e hinf (lineStructureMorphism K)
  rw [origin_ground, branchIso_ground K e hinf hK false, Category.comp_id, origin_ground] at h
  exact h

theorem branchIso_origin
    (hK : e.hom ≫ ProjectiveNode.structureMorphism K = ProjectiveNode.structureMorphism K)
    (b : Bool) : NodeIntersection.projectiveOrigin K ≫ (branchIso K e hinf b).hom =
      NodeIntersection.projectiveOrigin K := by
  have h : nodeTransport K e hinf ≫ NodeIntersection.projectiveOrigin K =
      NodeIntersection.projectiveOrigin K ≫ (branchIso K e hinf b).hom := by
    cases b
    · exact nodeTransport_fst K e hinf
    · exact nodeTransport_snd K e hinf
  rw [nodeTransport_eq_id K e hinf hK, Category.id_comp] at h
  exact h.symm

theorem branchIso_infinity (b : Bool) : infinityPoint K ≫ (branchIso K e hinf b).hom = infinityPoint K := by
  let : IsClosedImmersion (componentMorphism K b) := componentMorphism_isClosedImmersion K b
  apply (cancel_mono (componentMorphism K b)).mp
  rw [Category.assoc, branchIso_hom_fac, ← Category.assoc, ← conicMark_infinity, hinf]

theorem branchIso_one
    (hone : ∀ b : Bool, conicMark K (movingLabel b) ≫ e.hom = conicMark K (movingLabel b))
    (b : Bool) : affinePoint K 1 ≫ (branchIso K e hinf b).hom = affinePoint K 1 := by
  let : IsClosedImmersion (componentMorphism K b) := componentMorphism_isClosedImmersion K b
  apply (cancel_mono (componentMorphism K b)).mp
  rw [Category.assoc, branchIso_hom_fac, ← Category.assoc, ← conicMark_moving, hone]

theorem branchIso_eq_refl
    (hK : e.hom ≫ ProjectiveNode.structureMorphism K = ProjectiveNode.structureMorphism K)
    (hone : ∀ b : Bool, conicMark K (movingLabel b) ≫ e.hom = conicMark K (movingLabel b))
    (b : Bool) : branchIso K e hinf b = Iso.refl _ := by
  apply ProjectiveLineRigidity.three_point_rigidity K
  · exact branchIso_ground K e hinf hK b
  · rw [affineZero_eq_origin]
    exact branchIso_origin K e hinf hK b
  · exact branchIso_one K e hinf hone b
  · exact branchIso_infinity K e hinf b

include hinf in
@[reassoc] theorem component_fixed
    (hK : e.hom ≫ ProjectiveNode.structureMorphism K = ProjectiveNode.structureMorphism K)
    (hone : ∀ b : Bool, conicMark K (movingLabel b) ≫ e.hom = conicMark K (movingLabel b))
    (b : Bool) : componentMorphism K b ≫ e.hom = componentMorphism K b := by
  rw [← branchIso_hom_fac K e hinf b, branchIso_eq_refl K e hinf hK hone b,
    Iso.refl_hom, Category.id_comp]
end WP.Geometry.ZeroMarkedRigidity
