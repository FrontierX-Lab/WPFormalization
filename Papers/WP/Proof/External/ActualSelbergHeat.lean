import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalPositiveRealSelbergHeat

/-! The original all-complex Selberg heat identity on the actual laplacian. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.RegularizedHeat.Classical
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

/-- The exact unchanged approved target: three full integrability clauses
and the four-term actual spectral/geometric identity for ALL Re(z)>0.
The proof uses the original positive-real identity and analytic continuation. -/
theorem actual_selberg_heat
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ClassicalActualSelbergHeatTarget Γ C E hG := by
  exact actual_selberg_heat_from_positive_real_identity Γ C E hG
    (fun hE hf t ht => actual_selberg_positive_real_identity Γ C E hG hE hf t ht)

end WP.V5.Stage1.RegularizedHeat.Classical
