import Papers.WP.Proof.Geometry.Node.ProjectiveLineIntegral
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeIntersection

/-! Connectedness of the unchanged nodal conic follows from its two actual
closed P¹ components, their actual scheme intersection, and the proved cover. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveNodalGeometry
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

/-- The common point is obtained from the actual categorical intersection ≅ Spec K. -/
theorem component_ranges_meet : (Set.range (componentMorphism K false) ∩
    Set.range (componentMorphism K true)).Nonempty := by
  let q : Spec (CommRingCat.of K) := Classical.choice inferInstance
  let t := (NodeIntersection.globalIntersectionSpecIso K).inv q
  have h : (NodeIntersection.globalIntersectionSpecIso K).inv ≫
      pullback.fst (componentMorphism K false) (componentMorphism K true) ≫
        componentMorphism K false = nodeSection K :=
    NodeIntersection.globalIntersectionSpecIso_inv_node K
  have hn : componentMorphism K false
      (pullback.fst (componentMorphism K false) (componentMorphism K true) t) = nodeSection K q :=
    congrArg (fun f => f q) h
  refine ⟨nodeSection K q,
    ⟨pullback.fst (componentMorphism K false) (componentMorphism K true) t, hn⟩,
    ⟨pullback.snd (componentMorphism K false) (componentMorphism K true) t, ?_⟩⟩
  exact (congrArg (fun f => f t)
    (pullback.condition (f := componentMorphism K false) (g := componentMorphism K true))).symm.trans hn

theorem conic_connected : ConnectedSpace (ProjectiveNode.conic K) := by
  let : ConnectedSpace (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_connected K
  rw [connectedSpace_iff_univ, ← componentMorphism_cover K]
  exact IsConnected.union (component_ranges_meet K)
    (isConnected_range (componentMorphism K false).continuous)
    (isConnected_range (componentMorphism K true).continuous)

theorem complexConic_connected : ConnectedSpace ProjectiveNode.complexConic := conic_connected ℂ

end WP.Geometry.ProjectiveNodalGeometry
