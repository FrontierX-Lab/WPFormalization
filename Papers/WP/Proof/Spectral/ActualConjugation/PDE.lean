import Papers.WP.Proof.Spectral.V5ActualLaplacian

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualConjugation
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma zeroExtendedLift_conjugate (u:ActualPDE.Surface Γ→ℂ) :
    ActualPDE.zeroExtendedLift Γ (fun p=>star (u p))=
      Complex.conjCLE ∘ ActualPDE.zeroExtendedLift Γ u := by
  funext z
  unfold ActualPDE.zeroExtendedLift
  dsimp only [Function.comp_apply,Complex.conjCLE_apply]
  by_cases hz:0<z.im
  · rw [dite_eq_left hz,dite_eq_left hz]
    rfl
  · rw [dite_eq_right hz,dite_eq_right hz]
    exact (map_zero (starRingEnd ℂ)).symm

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The LITERAL actual differential expression commutes with complex
conjugation, including its original positive sign and y-squared factor. -/
theorem positiveHyperbolicExpression_conjugate (u:ActualPDE.Surface Γ→ℂ) (z:ℍ) :
    ActualPDE.positiveHyperbolicExpression Γ (fun p=>star (u p)) z=
      star (ActualPDE.positiveHyperbolicExpression Γ u z) := by
  unfold ActualPDE.positiveHyperbolicExpression
  rw [zeroExtendedLift_conjugate,InnerProductSpace.laplacian_CLE_comp_left]
  simp only [Function.comp_apply,Complex.conjCLE_apply,starRingEnd_apply]
  simp only [star_mul,star_neg,Complex.star_def,Complex.conj_ofReal]
  ring

lemma smoothSquareIntegrable_conjugate (u:ActualPDE.Surface Γ→ℂ)
    (hu:ActualPDE.IsSmoothSquareIntegrable Γ u) :
    ActualPDE.IsSmoothSquareIntegrable Γ (fun p=>star (u p)) := by
  constructor
  · rw [zeroExtendedLift_conjugate]
    exact Complex.conjCLE.contDiff.comp_contDiffOn hu.1
  · exact hu.2.star

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma hasCompactSupport_conjugate (u:ActualPDE.Surface Γ→ℂ) (hu:HasCompactSupport u) :
    HasCompactSupport (fun p=>star (u p)) := by
  rw [HasCompactSupport,tsupport]
  have hs:Function.support (fun p=>star (u p))=Function.support u := by
    ext p
    simp only [Function.mem_support,ne_eq,star_eq_zero]
  rw [hs]
  exact hu
end WP.V5.Spectral.ActualConjugation
