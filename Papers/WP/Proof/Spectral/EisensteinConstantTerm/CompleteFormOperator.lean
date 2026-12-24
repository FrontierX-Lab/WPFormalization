import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompleteFormCorePairing
import Papers.WP.Proof.Spectral.OperatorFormCore.FriedrichsInclusion

/-! The completed original first-order form represents the same original
closed quotient Laplacian on its entire Hilbert graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Stage1.DenseCuspZero WP.V5.Spectral.OperatorFormCore

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : GraphSingleValued (closedDifferentialGraph Γ))

local notation "D" => closedCoreFormGraph (univ : Set (ActualPDE.Surface Γ))
local notation "J" => originalCompleteFormMass Γ
local notation "V" => ActualOperator.H Γ

include hG in
theorem original_complete_form_mass_dense : DenseRange J := by
  apply (compactCoreGraph_dense Γ).mono
  rintro v ⟨p,hp,hV⟩
  obtain ⟨x,hMass,_⟩ := original_compact_core_lifts_to_complete_form Γ hG ⟨p,hp⟩
  exact ⟨x,hMass.trans hV⟩

/-- The completion of the actual smooth form represents the literal closed
operator, with equality of the entire original differential graph. -/
theorem original_complete_form_inclusionOperator_eq_laplacian :
    inclusionOperator J (original_complete_form_mass_injective Γ hG)
      (original_complete_form_mass_dense Γ hG) = laplacian Γ hG := by
  let A := laplacian Γ hG
  let B := inclusionOperator J (original_complete_form_mass_injective Γ hG)
    (original_complete_form_mass_dense Γ hG)
  have hA : IsSelfAdjoint A := laplacian_selfAdjoint Γ hG
  have hB : IsSelfAdjoint B :=
    inclusionOperator_selfAdjoint J (original_complete_form_mass_injective Γ hG)
      (original_complete_form_mass_dense Γ hG)
  have hCore : compactCoreGraph Γ ≤ B.graph := by
    intro p hp
    have h := original_compact_core_lifts_to_complete_form Γ hG ⟨p,hp⟩
    change (p.1,p.2) ∈ (inclusionOperator J (original_complete_form_mass_injective Γ hG)
      (original_complete_form_mass_dense Γ hG)).graph
    exact (inclusionOperator_representation J (original_complete_form_mass_injective Γ hG)
      (original_complete_form_mass_dense Γ hG) p.1 p.2).mpr h
  have hGraph : A.graph ≤ B.graph := by
    change (laplacian Γ hG).graph ≤ B.graph
    rw [laplacian_graph]
    change ((compactCoreGraph Γ).topologicalClosure : Set (V × V)) ⊆ (B.graph : Set (V × V))
    rw [Submodule.topologicalClosure_coe]
    exact closure_minimal hCore hB.isClosed
  have hAdjA : A.graph.adjoint = A.graph := by
    rw [←LinearPMap.adjoint_graph_eq_graph_adjoint hA.dense_domain,LinearPMap.isSelfAdjoint_def.mp hA]
  have hAdjB : B.graph.adjoint = B.graph := by
    rw [←LinearPMap.adjoint_graph_eq_graph_adjoint hB.dense_domain,LinearPMap.isSelfAdjoint_def.mp hB]
  have hRev : B.graph ≤ A.graph := by
    rw [←hAdjB,←hAdjA]
    intro p hp
    exact (Submodule.mem_adjoint_iff A.graph p).mpr fun a b hab =>
      (Submodule.mem_adjoint_iff B.graph p).mp hp a b (hGraph hab)
  exact LinearPMap.eq_of_eq_graph (le_antisymm hRev hGraph)

/-- The complete original variational identity holds on every original
graph pair, including the smooth resolvent remainders. -/
theorem original_graph_complete_form_representation (u w : V) :
    (u,w) ∈ (laplacian Γ hG).graph ↔
      ∃ x : D, J x=u ∧ ∀ y : D, ⟪y,x⟫_ℂ-⟪J y,J x⟫_ℂ=⟪J y,w⟫_ℂ := by
  rw [←original_complete_form_inclusionOperator_eq_laplacian Γ hG]
  exact inclusionOperator_representation J (original_complete_form_mass_injective Γ hG)
    (original_complete_form_mass_dense Γ hG) u w

#print axioms original_complete_form_inclusionOperator_eq_laplacian
#print axioms original_graph_complete_form_representation

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
