import Papers.WP.Proof.Geometry.Node.ProjectiveZeroMarkedPoints
import Papers.WP.Proof.Geometry.Node.ProjectiveGlobalNormalization

/-! The same zero marks on the actual global normalization: on each original
P¹ component the special points are exactly 0=node, 1=one mark, ∞=the other. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveNormalizationMarkedPoints
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents ProjectiveLineSpecialPoints ProjectiveZeroMarkedPoints
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNormalization WP.Geometry.ProjectiveZeroFiber
variable (K : Type*) [Field K]

def componentInjection (b : Bool) : projectiveLine K ⟶ ProjectiveBranchCover.Source K :=
  if b then coprod.inr else coprod.inl

@[reassoc] theorem componentInjection_cover (b : Bool) : componentInjection K b ≫
    ProjectiveBranchCover.coverMorphism K = componentMorphism K b := by
  cases b
  · exact ProjectiveBranchCover.inl_cover K
  · exact ProjectiveBranchCover.inr_cover K

def branchIntoNormalization (b : Bool) :
    projectiveLine K ⟶ (ProjectiveNormalization.genericMap K).normalization :=
  componentInjection K b ≫ (ProjectiveNormalization.normalizationIso K).inv

scoped instance branchIntoNormalization_open (b : Bool) :
    IsOpenImmersion (branchIntoNormalization K b) := by
  let : IsOpenImmersion (ProjectiveNormalization.normalizationIso K).inv := inferInstance
  cases b
  · change IsOpenImmersion ((coprod.inl : projectiveLine K ⟶ ProjectiveBranchCover.Source K) ≫
      (ProjectiveNormalization.normalizationIso K).inv)
    infer_instance
  · change IsOpenImmersion ((coprod.inr : projectiveLine K ⟶ ProjectiveBranchCover.Source K) ≫
      (ProjectiveNormalization.normalizationIso K).inv)
    infer_instance
open scoped WP.Geometry.ProjectiveNormalizationMarkedPoints

def normalizationPoint (b : Bool) (j : Fin 3) : Spec (CommRingCat.of K) ⟶
    (ProjectiveNormalization.genericMap K).normalization :=
  specialPoint K j ≫ branchIntoNormalization K b

@[reassoc] theorem normalizationPoint_from (b : Bool) (j : Fin 3) :
    normalizationPoint K b j ≫ (ProjectiveNormalization.genericMap K).fromNormalization =
      specialPoint K j ≫ componentMorphism K b := by
  rw [normalizationPoint, branchIntoNormalization, Category.assoc, Category.assoc,
    ProjectiveNormalization.normalizationIso_inv_from, componentInjection_cover]

@[reassoc] theorem normalizationPoint_node (b : Bool) :
    normalizationPoint K b 0 ≫ (ProjectiveNormalization.genericMap K).fromNormalization =
      nodeSection K := by
  rw [normalizationPoint_from]
  change affinePoint K 0 ≫ componentMorphism K b = _
  rw [affineZero_eq_origin, NodeIntersection.projectiveOrigin_to_node]

@[reassoc] theorem normalizationPoint_one (b : Bool) :
    normalizationPoint K b 1 ≫ (ProjectiveNormalization.genericMap K).fromNormalization =
      conicMark K (movingLabel b) := by
  rw [normalizationPoint_from, conicMark_moving]
  rfl

@[reassoc] theorem normalizationPoint_infinity (b : Bool) :
    normalizationPoint K b 2 ≫ (ProjectiveNormalization.genericMap K).fromNormalization =
      conicMark K (infinityLabel b) := by
  rw [normalizationPoint_from, conicMark_infinity]
  rfl

@[reassoc] theorem normalizationPoint_one_zeroFibre (b : Bool) :
    normalizationPoint K b 1 ≫ (ProjectiveNormalization.genericMap K).fromNormalization ≫
      (ProjectiveZeroFiber.zeroFibreIso K).hom = zeroMark K (movingLabel b) := by
  rw [normalizationPoint_one_assoc, conicMark, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc] theorem normalizationPoint_infinity_zeroFibre (b : Bool) :
    normalizationPoint K b 2 ≫ (ProjectiveNormalization.genericMap K).fromNormalization ≫
      (ProjectiveZeroFiber.zeroFibreIso K).hom = zeroMark K (infinityLabel b) := by
  rw [normalizationPoint_infinity_assoc, conicMark, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc] theorem normalizationPoint_one_total (b : Bool) :
    normalizationPoint K b 1 ≫ (ProjectiveNormalization.genericMap K).fromNormalization ≫
      ProjectiveZeroFiber.specializationMorphism K =
        ProjectiveZeroFiber.zeroPoint K ≫ ProjectiveSmoothingSections.fourSections K (movingLabel b) := by
  rw [normalizationPoint_one_assoc, conicMark_specialization]

@[reassoc] theorem normalizationPoint_infinity_total (b : Bool) :
    normalizationPoint K b 2 ≫ (ProjectiveNormalization.genericMap K).fromNormalization ≫
      ProjectiveZeroFiber.specializationMorphism K =
        ProjectiveZeroFiber.zeroPoint K ≫ ProjectiveSmoothingSections.fourSections K (infinityLabel b) := by
  rw [normalizationPoint_infinity_assoc, conicMark_specialization]

@[reassoc] theorem nodeSection_ground : nodeSection K ≫ ProjectiveNode.structureMorphism K = 𝟙 _ := by
  rw [nodeSection, Category.assoc, ProjectiveNode.nodeChartEmbedding_base, ← Spec.map_comp,
    ← Spec.map_id (CommRingCat.of K)]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact (NodeAlgebra.nodeResidue K).commutes c

@[reassoc] theorem normalizationPoint_ground (b : Bool) (j : Fin 3) :
    normalizationPoint K b j ≫ (ProjectiveNormalization.genericMap K).fromNormalization ≫
      ProjectiveNode.structureMorphism K = 𝟙 _ := by
  fin_cases j
  · exact (normalizationPoint_node_assoc K b (ProjectiveNode.structureMorphism K)).trans
      (nodeSection_ground K)
  · exact (normalizationPoint_one_assoc K b (ProjectiveNode.structureMorphism K)).trans
      (conicMark_ground K (movingLabel b))
  · exact (normalizationPoint_infinity_assoc K b (ProjectiveNode.structureMorphism K)).trans
      (conicMark_ground K (infinityLabel b))

theorem normalizationPoints_pairwise_disjoint (b : Bool) : Pairwise fun i j : Fin 3 =>
    Disjoint (Set.range (normalizationPoint K b i)) (Set.range (normalizationPoint K b j)) := by
  intro i j hij
  have hd := specialPoints_pairwise_disjoint K hij
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have he : specialPoint K j y = specialPoint K i x := by
    apply (branchIntoNormalization K b).isOpenEmbedding.injective
    exact hy
  exact (Set.disjoint_left.mp hd) ⟨x, rfl⟩ ⟨y, he⟩

theorem normalizationPoints_intersection_isEmpty (b : Bool) (i j : Fin 3) (hij : i ≠ j) :
    IsEmpty ↑(pullback (C := Scheme) (normalizationPoint K b i) (normalizationPoint K b j)) :=
  Scheme.isEmpty_pullback _ _ (normalizationPoints_pairwise_disjoint K b hij)

theorem branch_special_points (b : Bool) :
    normalizationPoint K b 0 ≫ (ProjectiveNormalization.genericMap K).fromNormalization = nodeSection K ∧
    normalizationPoint K b 1 ≫ (ProjectiveNormalization.genericMap K).fromNormalization = conicMark K (movingLabel b) ∧
    normalizationPoint K b 2 ≫ (ProjectiveNormalization.genericMap K).fromNormalization = conicMark K (infinityLabel b) ∧
    Pairwise (fun i j : Fin 3 => Disjoint (Set.range (normalizationPoint K b i))
      (Set.range (normalizationPoint K b j))) :=
  ⟨normalizationPoint_node K b, normalizationPoint_one K b,
    normalizationPoint_infinity K b, normalizationPoints_pairwise_disjoint K b⟩

theorem complexBranch_special_points (b : Bool) :
    normalizationPoint ℂ b 0 ≫ (ProjectiveNormalization.genericMap ℂ).fromNormalization = nodeSection ℂ ∧
    normalizationPoint ℂ b 1 ≫ (ProjectiveNormalization.genericMap ℂ).fromNormalization = conicMark ℂ (movingLabel b) ∧
    normalizationPoint ℂ b 2 ≫ (ProjectiveNormalization.genericMap ℂ).fromNormalization = conicMark ℂ (infinityLabel b) ∧
    Pairwise (fun i j : Fin 3 => Disjoint (Set.range (normalizationPoint ℂ b i))
      (Set.range (normalizationPoint ℂ b j))) := branch_special_points ℂ b

end WP.Geometry.ProjectiveNormalizationMarkedPoints
