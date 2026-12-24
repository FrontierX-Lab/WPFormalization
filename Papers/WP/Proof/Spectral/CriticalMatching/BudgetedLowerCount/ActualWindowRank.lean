import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ActualObservationInjection

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.BudgetedLowerCount
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection
open scoped UpperHalfPlane MatrixGroups

/-- The literal projected trial map is injective when its actual observation
composition is within one of the identity. No dimension equality is assumed;
the conclusion is a LOWER bound for the actual positive-window multiplicity. -/
theorem actual_window_dimension_lower_bound {k : ℕ}
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) (t : ℝ)
    [FiniteDimensional ℂ (actualWindowSpace Γ hG t)]
    (h f : Fin k → ActualPDE.L2Space Γ) (ε : ℝ) (hε : ε<1)
    (herr : ‖((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL).comp
      (actualProjectedTrialMap Γ hG t f)-ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))‖≤ε) :
    k≤Module.finrank ℂ (actualWindowSpace Γ hG t) := by
  let F := actualProjectedTrialMap Γ hG t f
  let T := (actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL
  have hTF : Function.Injective (T.comp F) :=
    injective_of_norm_sub_id_lt_one (T.comp F) (herr.trans_lt hε)
  have hF : Function.Injective F := fun _ _ he=>hTF (congrArg T he)
  have hdim := LinearMap.finrank_le_finrank_of_injective (f:=F.toLinearMap) hF
  simpa only [finrank_euclideanSpace_fin] using hdim

end WP.V5.Stage1.BudgetedLowerCount
