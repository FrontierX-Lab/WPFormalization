import Papers.WP.Proof.Spectral.EisensteinPhase.ActualDeterminantGrowth
import Papers.WP.Proof.Spectral.EisensteinPhase.ActualRightPoleList
import Papers.WP.Proof.Spectral.EisensteinPhase.PoleCorrectionPhase

/-! The frozen phase decomposition of the same original width-one
scattering determinant follows from its pole-corrected contractivity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ResidualPoleProposal CriticalScattering

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)

theorem actual_residual_pole_decomposition_native :
    ClassicalActualResidualPoleTarget Γ C E := by
  classical
  intro hE hArea
  let φ := scatteringDeterminant Γ C E
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  obtain ⟨M,p,hp,hDict⟩ := exists_actual_scattering_right_pole_dictionary Γ C E hE hArea
  have hC (r : ℝ) : AnalyticAt ℂ φ (criticalBoundaryPoint r) ∧ ‖φ (criticalBoundaryPoint r)‖=1 :=
    actual_scattering_determinant_critical Γ C E hE hArea r
  obtain ⟨F,hF,hAgree⟩ := exists_analytic_real_pole_correction p (fun j => (hp j).1) φ
    (fun z hz => (hDict z hz).1) (fun z hz hn => (hDict z hz).2.2 hn)
    (fun r => (hC r).1)
  obtain ⟨B,hB,hGrowth,hAxis⟩ := actual_pole_correction_growth Γ C E hG hArea hE
    p (fun j => (hp j).1) F hF hAgree
  obtain ⟨S,hSC,hS,hPhase⟩ := phase_decomposition_of_pole_correction φ F C.count p
    (fun j => (hp j).1) hC hF hAgree B hB hGrowth hAxis
  refine ⟨M,p,1,S,hp,hDict,le_rfl,hSC,hS,fun r => ?_⟩
  simpa only [Real.log_one,mul_zero,zero_add,logDeriv_apply,criticalBoundaryPoint] using hPhase r

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
