import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletSpectrum
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspConnectedCore

/-! Exact statement of the classical all-Dirichlet Cheeger inequality on
the original finite-area quotient's compact horocycle core. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The classical Dirichlet bound on the same measured subset, compact
interior form, and Friedrichs operator. See Cheeger (1970), pp. 195–199,
and Lu, *Geometric Analysis*, Definition 6.2 and Theorem 6.5. -/
def CompactCoreDirichletCheegerInput : Prop :=
  ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ],
    OrbitSurface.area Γ Set.univ ≠ ⊤ →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
    ∀ _hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ),
    let M := deepParabolicTruncation Γ δ
    ∀ (hInjective : Function.Injective (coreFormProjection M))
      (hDense : DenseRange (coreFormProjection M)),
      originalCoreDirichletCheeger Γ M ^ 2 / 4 ≤ ENNReal.ofReal
        (sInf (PartialSpectral.realSpectrum
          (originalCoreDirichletLaplacianAtProjection M hInjective hDense)))

/-- Supplying the original projection proofs is equivalent to stating the
classical inequality directly for the canonically constructed operator. -/
theorem compactCoreDirichletCheegerInput_iff_original :
    CompactCoreDirichletCheegerInput ↔
      ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ],
        OrbitSurface.area Γ Set.univ ≠ ⊤ →
        ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        ∀ hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ),
        let M := deepParabolicTruncation Γ δ
        originalCoreDirichletCheeger Γ M ^ 2 / 4 ≤ ENNReal.ofReal
          (sInf (PartialSpectral.realSpectrum (originalCoreDirichletLaplacian M hG))) := by
  constructor
  · intro h Γ _ _ hArea δ hδ hQuarter hG
    let M := deepParabolicTruncation Γ δ
    exact h Γ hArea δ hδ hQuarter hG
      (coreFormProjection_injective M hG) (coreFormProjection_dense M hG)
  · intro h Γ _ _ hArea δ hδ hQuarter hG
    dsimp only
    intro hInjective hDense
    exact h Γ hArea δ hδ hQuarter hG

end WP.V5.Stage1.DenseCuspZero
