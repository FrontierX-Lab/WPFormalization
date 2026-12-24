import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletFormRayleigh
import Papers.WP.Proof.Spectral.OperatorFormCore.FriedrichsInclusion

/-! The self-adjoint Dirichlet Laplacian associated with the original
polarized compact-core form by its concrete Riesz resolvent. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.DenseCuspZero

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.OperatorFormCore

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The same Friedrichs operator when the proofs about the original
mass projection have already been supplied. -/
def originalCoreDirichletLaplacianAtProjection (M : Set (ActualPDE.Surface Γ))
    (hInjective : Function.Injective (coreFormProjection M))
    (hDense : DenseRange (coreFormProjection M)) : CoreL2 M →ₗ.[ℂ] CoreL2 M :=
  inclusionOperator (D := closedCoreFormGraph M) (H := CoreL2 M)
    (coreFormProjection M) hInjective hDense

/-- The Friedrichs Dirichlet Laplacian of the actual original core. -/
def originalCoreDirichletLaplacian (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    CoreL2 M →ₗ.[ℂ] CoreL2 M :=
  inclusionOperator (D := closedCoreFormGraph M) (H := CoreL2 M) (coreFormProjection M) (coreFormProjection_injective M hG) (coreFormProjection_dense M hG)

/-- Proof irrelevance gives the identical operator on the same closed
form, including its domain and graph. -/
theorem originalCoreDirichletLaplacianAtProjection_eq (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hInjective : Function.Injective (coreFormProjection M))
    (hDense : DenseRange (coreFormProjection M)) :
    originalCoreDirichletLaplacianAtProjection M hInjective hDense =
      originalCoreDirichletLaplacian M hG := rfl

theorem originalCoreDirichletLaplacian_isSelfAdjoint (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    IsSelfAdjoint (originalCoreDirichletLaplacian M hG) := by
  unfold originalCoreDirichletLaplacian
  apply inclusionOperator_selfAdjoint

/-- The graph tests the actual compact-core Dirichlet polarization on
the entire closed form domain, with the same mass inclusion. -/
theorem originalCoreDirichletLaplacian_graph_iff (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u w : CoreL2 M) :
    (u,w) ∈ (originalCoreDirichletLaplacian M hG).graph ↔
      ∃ x : closedCoreFormGraph M, coreFormProjection M x = u ∧
        ∀ z : closedCoreFormGraph M, actualDirichletPolarization M z x = inner ℂ (coreFormProjection M z) w := by
  rw [originalCoreDirichletLaplacian, inclusionOperator_representation]
  simp only [actualDirichletPolarization_inner, add_sub_cancel_left]

end WP.V5.Stage1.DenseCuspZero
