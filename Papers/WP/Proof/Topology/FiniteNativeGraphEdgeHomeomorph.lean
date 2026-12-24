import Papers.WP.Proof.Geometry.ActualFrontierEdgeReparametrization

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set unitInterval _root_.Topology

namespace WP.Topology.RationalNativeGraph

variable {X V J : Type} [TopologicalSpace X] (d : Data X V J)
variable (η : J → I ≃ₜ I) (h₀ : ∀ j, η j 0 = 0) (h₁ : ∀ j, η j 1 = 1)

/-- The actual parameter quotient descends each endpoint-fixing interval map. -/
def edgeReparamMap : Space d → Space d :=
  descend (parameterMap d) (parameterMap_surjective d)
    (blendedLift d id id (fun _ => false) η 0)
    (blendedLift_fibers d d id id (fun _ => false)
      (start_value d) (finish_value d) η h₀ h₁ 0)

lemma edgeReparamMap_vertex (v : V) :
    edgeReparamMap d η h₀ h₁ (vertex d v) = vertex d v :=
  descend_comp (parameterMap d) (parameterMap_surjective d) _ _ (.inl v)

lemma edgeReparamMap_arc (j : J) (t : I) :
    edgeReparamMap d η h₀ h₁ (arc d j t) = arc d j (η j t) := by
  change descend (parameterMap d) (parameterMap_surjective d) _ _
    (parameterMap d (.inr (j, t))) = _
  rw [descend_comp]
  exact congrArg (arc d j) (Icc.convexComb_zero _ _)

include h₀ in
lemma edgeParameter_symm_zero (j : J) : (η j).symm 0 = 0 := by
  apply (η j).injective
  exact ((η j).apply_symm_apply 0).trans (h₀ j).symm

include h₁ in
lemma edgeParameter_symm_one (j : J) : (η j).symm 1 = 1 := by
  apply (η j).injective
  exact ((η j).apply_symm_apply 1).trans (h₁ j).symm

variable [TopologicalSpace V] [DiscreteTopology V]
variable [TopologicalSpace J] [DiscreteTopology J]
variable [Finite V] [Finite J] [T2Space X]

lemma continuous_edgeReparamMap : Continuous (edgeReparamMap d η h₀ h₁) := by
  apply continuous_descend (parameterMap d) (parameterMap_quotient d)
  apply continuous_sumElim.mpr
  refine ⟨continuous_vertex d, ?_⟩
  apply continuous_prod_of_discrete_left.mpr
  intro j
  change Continuous (fun t : I => arc d j
    (Icc.convexComb (η j t) (turn false t) 0))
  simp only [Icc.convexComb_zero]
  change Continuous (arc d j ∘ η j)
  exact (continuous_arc d j).comp (η j).continuous

/-- Genuine homeomorphism of the finite native graph, fixing every original vertex.
Its inverse is independently descended from the inverse interval homeomorphisms. -/
def finiteEdgeReparamHomeomorph : Space d ≃ₜ Space d where
  toFun := edgeReparamMap d η h₀ h₁
  invFun := edgeReparamMap d (fun j => (η j).symm)
    (edgeParameter_symm_zero η h₀) (edgeParameter_symm_one η h₁)
  left_inv x := by
    obtain ⟨p, rfl⟩ := parameterMap_surjective d x
    rcases p with v | ⟨j, t⟩
    · rw [parameterMap_vertex, edgeReparamMap_vertex, edgeReparamMap_vertex]
    · rw [parameterMap_arc, edgeReparamMap_arc, edgeReparamMap_arc,
        (η j).symm_apply_apply]
  right_inv x := by
    obtain ⟨p, rfl⟩ := parameterMap_surjective d x
    rcases p with v | ⟨j, t⟩
    · rw [parameterMap_vertex, edgeReparamMap_vertex, edgeReparamMap_vertex]
    · rw [parameterMap_arc, edgeReparamMap_arc, edgeReparamMap_arc,
        (η j).apply_symm_apply]
  continuous_toFun := continuous_edgeReparamMap d η h₀ h₁
  continuous_invFun := continuous_edgeReparamMap d _ _ _

lemma finiteEdgeReparamHomeomorph_vertex (v : V) :
    finiteEdgeReparamHomeomorph d η h₀ h₁ (vertex d v) = vertex d v :=
  edgeReparamMap_vertex d η h₀ h₁ v

lemma finiteEdgeReparamHomeomorph_arc (j : J) (t : I) :
    finiteEdgeReparamHomeomorph d η h₀ h₁ (arc d j t) = arc d j (η j t) :=
  edgeReparamMap_arc d η h₀ h₁ j t

lemma finiteEdgeReparamHomeomorph_symm_arc (j : J) (t : I) :
    (finiteEdgeReparamHomeomorph d η h₀ h₁).symm (arc d j t) = arc d j ((η j).symm t) :=
  edgeReparamMap_arc d (fun k => (η k).symm)
    (edgeParameter_symm_zero η h₀) (edgeParameter_symm_one η h₁) j t

end WP.Topology.RationalNativeGraph
