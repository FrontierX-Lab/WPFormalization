import Papers.WP.Proof.Geometry.Node.ProjectiveLineGlobalSections
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeBranchSpecialPointRigidity
import Papers.WP.Proof.Geometry.Node.ProjectiveNodalConicReduced

/-! True global sections on the original nodal conic. Detection by the
closed component cover uses actual affine-line morphisms and dominant ext. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.NodalConicSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open ProjectiveNodeComponents ProjectiveLineSpecialPoints NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

theorem component_section_ext (s t : Γ(ProjectiveNode.conic K, ⊤))
    (h : ∀ b : Bool, (componentMorphism K b).appTop s = (componentMorphism K b).appTop t) :
    s = t := by
  apply GroundSections.sectionMorphism_injective (ProjectiveNode.structureMorphism K)
  have hc : ProjectiveBranchCover.coverMorphism K ≫
      GroundSections.sectionMorphism (ProjectiveNode.structureMorphism K) s =
    ProjectiveBranchCover.coverMorphism K ≫
      GroundSections.sectionMorphism (ProjectiveNode.structureMorphism K) t := by
    have hb (b : Bool) : componentMorphism K b ≫
        GroundSections.sectionMorphism (ProjectiveNode.structureMorphism K) s =
      componentMorphism K b ≫ GroundSections.sectionMorphism (ProjectiveNode.structureMorphism K) t := by
      rw [GroundSections.sectionMorphism_comp, GroundSections.sectionMorphism_comp,
        ZeroMarkedRigidity.component_ground, h b]
    apply coprod.hom_ext
    · rw [← Category.assoc, ProjectiveBranchCover.inl_cover,
        ← Category.assoc, ProjectiveBranchCover.inl_cover]
      exact hb false
    · rw [← Category.assoc, ProjectiveBranchCover.inr_cover,
        ← Category.assoc, ProjectiveBranchCover.inr_cover]
      exact hb true
  let : IsReduced (ProjectiveNode.conic K) := ProjectiveNodalReduced.conic_reduced K
  let : Surjective (ProjectiveBranchCover.coverMorphism K) :=
    ⟨ProjectiveBranchCover.coverMorphism_surjective K⟩
  exact ext_of_isDominant_of_isSeparated
    (Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)))
    (by rw [GroundSections.sectionMorphism_ground, GroundSections.sectionMorphism_ground])
    (ProjectiveBranchCover.coverMorphism K) hc

theorem node_evaluation_component (s : Γ(ProjectiveNode.conic K, ⊤)) (b : Bool) :
    GroundSections.evaluation (NodeIntersection.projectiveOrigin K) ((componentMorphism K b).appTop s) =
      GroundSections.evaluation (nodeSection K) s := by
  have h := congrArg (fun f : Spec (CommRingCat.of K) ⟶ ProjectiveNode.conic K => f.appTop)
    (NodeIntersection.projectiveOrigin_to_node K b)
  rw [Scheme.Hom.comp_appTop] at h
  change ((componentMorphism K b).appTop ≫ (NodeIntersection.projectiveOrigin K).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of K)).hom) s = _
  rw [← Category.assoc, h]
  rfl

theorem constants_bijective : Function.Bijective
    (GroundSections.constants (ProjectiveNode.structureMorphism K)) := by
  constructor
  · have h := GroundSections.constants_evaluation (ProjectiveNode.structureMorphism K)
      (nodeSection K) (ProjectiveNormalizationMarkedPoints.nodeSection_ground K)
    intro a b hab
    have hh := congrArg (GroundSections.evaluation (nodeSection K)) hab
    change (GroundSections.constants (ProjectiveNode.structureMorphism K) ≫
      GroundSections.evaluation (nodeSection K)) a =
        (GroundSections.constants (ProjectiveNode.structureMorphism K) ≫
          GroundSections.evaluation (nodeSection K)) b at hh
    rw [h] at hh
    exact hh
  · intro s
    obtain ⟨a, ha⟩ := (ProjectiveLineSections.constants_bijective K).surjective
      ((componentMorphism K false).appTop s)
    obtain ⟨b, hb⟩ := (ProjectiveLineSections.constants_bijective K).surjective
      ((componentMorphism K true).appTop s)
    have he : a = b := by
      have h := (node_evaluation_component K s false).trans (node_evaluation_component K s true).symm
      rw [← ha, ← hb] at h
      have hconst := GroundSections.constants_evaluation (lineStructureMorphism K)
        (NodeIntersection.projectiveOrigin K) (ZeroMarkedRigidity.origin_ground K)
      change (GroundSections.constants (lineStructureMorphism K) ≫
        GroundSections.evaluation (NodeIntersection.projectiveOrigin K)) a =
          (GroundSections.constants (lineStructureMorphism K) ≫
            GroundSections.evaluation (NodeIntersection.projectiveOrigin K)) b at h
      rw [hconst] at h
      exact h
    refine ⟨a, component_section_ext K _ s ?_⟩
    intro d
    have h := GroundSections.constants_naturality (componentMorphism K d)
      (ProjectiveNode.structureMorphism K)
    rw [ZeroMarkedRigidity.component_ground] at h
    change (GroundSections.constants (ProjectiveNode.structureMorphism K) ≫
      (componentMorphism K d).appTop) a = _
    rw [h]
    cases d
    · exact ha
    · rw [he]; exact hb

def globalSectionsEquiv :
    letI := GroundSections.groundAlgebra (ProjectiveNode.structureMorphism K)
    K ≃ₐ[K] Γ(ProjectiveNode.conic K, ⊤) :=
  GroundSections.constantsEquiv _ (constants_bijective K)

theorem globalSectionsEquiv_evaluation (s : Γ(ProjectiveNode.conic K, ⊤)) :
    letI := GroundSections.groundAlgebra (ProjectiveNode.structureMorphism K)
    GroundSections.evaluation (nodeSection K) s = (globalSectionsEquiv K).symm s :=
  GroundSections.evaluation_eq_symm _ (constants_bijective K) _
    (ProjectiveNormalizationMarkedPoints.nodeSection_ground K) s
end WP.Geometry.NodalConicSections
