import Papers.WP.Proof.Spectral.Funnel.Energy.FermiLaplacian
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent

/-! The existing compact quotient descent gives a pair in the literal
defining compact graph, before graph closure. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.FunnelModes

open Set MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Stage1.MarkedQuotientTransport
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every actual smooth compact test produces its literal descended
Laplacian in the original compact graph, with the same quotient measure. -/
theorem actual_compact_smooth_graph_pair
    (w : ActualPDE.Surface Γ → ℂ) (hw : ActualPDE.IsSmoothSquareIntegrable Γ w)
    (hsupp : HasCompactSupport w) :
    ∃ v : ActualPDE.Surface Γ → ℂ, ∃ hv : MemLp v 2 (OrbitSurface.area Γ),
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ w z = v (OrbitSurface.projection Γ z)) ∧
      (hw.2.toLp w, hv.toLp v) ∈ ActualOperator.compactCorePairs Γ := by
  obtain ⟨v, _, _, hv, hD⟩ := exists_actual_compact_laplacian Γ w hw.1 hsupp
  exact ⟨v, hv, hD, w, v, hw, hv, hsupp, hD, rfl, rfl⟩

end WP.V5.Spectral.FunnelModes
