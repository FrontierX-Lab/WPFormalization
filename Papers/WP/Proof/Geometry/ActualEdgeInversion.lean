import Papers.WP.Proof.Geometry.ActualCyclicEdgeLabels

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.Geometry.HyperbolicDirichlet

/-- The inverse of each actual edge label labels another actual cyclic edge.  This is
proved by the original whole-facet action, without assuming inverse closure of F. -/
theorem exists_actual_inverse_edge_label (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    ∃ j : Fin (dirichletVertices Γ o F).card,
      actualEdgeLabel Γ hf o F hD j = (actualEdgeLabel Γ hf o F hD i)⁻¹ := by
  obtain ⟨γ, j, hγ, himg⟩ := exists_actual_cyclic_side_partner Γ hf o F hD i
  have hγeq := actualEdgeLabel_unique Γ hf o F hD i (γ : Γ) hγ
  have hn := metric_contact_nonempty_of_closed_segment Γ hf o F hD (γ : Γ) _ _
    (orderedDirichletVertex_adjacent_ne Γ hf o F hD i) hγ
  have hp := kleinAction_image_closed_contact Γ hf o F hD (γ : Γ) hn
  rw [hγ, himg] at hp
  have he := actualEdgeLabel_unique Γ hf o F hD j (γ : Γ)⁻¹ hp.symm
  exact ⟨j, by rw [← hγeq]; exact he.symm⟩

/-- The actual inverse-edge index is constructed from the proved geometric existence. -/
def actualEdgePartner (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : Fin (dirichletVertices Γ o F).card :=
  Classical.choose (exists_actual_inverse_edge_label Γ hf o F hD i)

theorem actualEdgePartner_label (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    actualEdgeLabel Γ hf o F hD (actualEdgePartner Γ hf o F hD i) =
      (actualEdgeLabel Γ hf o F hD i)⁻¹ :=
  Classical.choose_spec (exists_actual_inverse_edge_label Γ hf o F hD i)

theorem actualEdgePartner_involutive (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Function.Involutive (actualEdgePartner Γ hf o F hD) := by
  intro i
  apply actualEdgeLabel_injective Γ hf o F hD
  rw [actualEdgePartner_label, actualEdgePartner_label, inv_inv]

/-- A permutation of the actual finite cyclic edge indices, induced by original group
inversion.  It is not an input pairing table. -/
def actualEdgePairing (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F) :
    Equiv.Perm (Fin (dirichletVertices Γ o F).card) :=
  (actualEdgePartner_involutive Γ hf o F hD).toPerm

theorem actualEdgePairing_apply (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    actualEdgePairing Γ hf o F hD i = actualEdgePartner Γ hf o F hD i := rfl

/-- The permutation is realized by the original inverse deck action on the entire
closed facet, including every ideal endpoint. -/
theorem actualEdgePartner_whole_facet (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
      (((actualEdgeLabel Γ hf o F hD i)⁻¹ : Γ) : SL(2, ℝ))) '' actualCyclicEdge Γ o F hD i =
        actualCyclicEdge Γ o F hD (actualEdgePartner Γ hf o F hD i) := by
  have hn := metric_contact_nonempty_of_closed_segment Γ hf o F hD
    (actualEdgeLabel Γ hf o F hD i) _ _ (orderedDirichletVertex_adjacent_ne Γ hf o F hD i)
    (actualEdgeLabel_contact Γ hf o F hD i)
  rw [← actualEdgeLabel_contact Γ hf o F hD i,
    kleinAction_image_closed_contact Γ hf o F hD _ hn,
    ← actualEdgePartner_label Γ hf o F hD i, actualEdgeLabel_contact]

/-- Inverse closure holds for the labels of genuine edges, as a conclusion about the
actual chosen finite set, rather than an assumption on that set. -/
theorem actualEdgeLabel_inverse_mem (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (i : Fin (dirichletVertices Γ o F).card) : (actualEdgeLabel Γ hf o F hD i)⁻¹ ∈ F := by
  rw [← actualEdgePartner_label Γ hf o F hD i]
  exact actualEdgeLabel_mem Γ hf o F hD _

end WP.Geometry.HyperbolicDirichlet
