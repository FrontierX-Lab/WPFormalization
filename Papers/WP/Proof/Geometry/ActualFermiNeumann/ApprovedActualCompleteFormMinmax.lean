import Papers.WP.Proof.Geometry.ActualFermiNeumann.ActualCompleteFormMinmax
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualCompleteFormMinmaxTarget

/-! ONE exact ordinary form-minmax specialization on the SAME complete actual
operator. Root e3c1888dd907d0916242bf48ed9c15de041ea7f7fc8ed5668717da15e309e99e
approved the original 31e72681 target after the full a863 Teschl/Kato proof.
No operator positivity, essential gap, kernel, trial or paper estimate is supplied. -/

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar.ApprovedClassical
open ClassicalTargets WP.V5.Task2.CriticalMoving

/-- Classical minmax for the original complete double-supremum form. -/
theorem actual_complete_form_minmax
    (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Gamma)) :
    ActualCompleteFormMinmaxTarget Gamma hG :=
  actual_complete_form_minmax_native Gamma hG

end WP.V5.Stage1.FermiCollar.ApprovedClassical
