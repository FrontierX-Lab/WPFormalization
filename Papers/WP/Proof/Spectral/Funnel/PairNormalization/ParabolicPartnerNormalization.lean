import Papers.WP.Proof.Spectral.Funnel.Word.FunnelIntegerPowers
import Papers.WP.Proof.Geometry.HyperbolicClassification

/-! Exact one-conjugator matrix normalization of a parabolic partner. No
surface marking or native F_s identification is assumed here. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ParabolicPairProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof
open scoped MatrixGroups

lemma parabolicA_inv (a : ℝ) : (parabolicA a)⁻¹=parabolicA (-a) := by
  rw [←zpow_neg_one,parabolicA_zpow]
  norm_num

/-- Translate the fixed point of the second genuine trace2 parabolic to0;
the first positive horizontal generator is unchanged by this translation. -/
theorem normalize_parabolic_partner (Y : SL(2,ℝ))
    (htr : Matrix.trace Y.val=2) (hc : Y 1 0 ≠ 0) :
    parabolicA ((1-Y 0 0)/Y 1 0)*Y*(parabolicA ((1-Y 0 0)/Y 1 0))⁻¹=
      parabolicB (-(Y 1 0)) := by
  have ht : Y 0 0+Y 1 1=2 := by simpa only [Matrix.trace_fin_two] using htr
  have hd : Y 0 0*Y 1 1-Y 0 1*Y 1 0=1 := by
    simpa only [Matrix.det_fin_two] using Y.property
  rw [parabolicA_inv]
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  change (!![1,(1-Y 0 0)/Y 1 0;0,1]*Y.val)*!![1,-((1-Y 0 0)/Y 1 0);0,1]=
    !![1,0;-(-(Y 1 0)),1]
  simp only [neg_neg]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals norm_num [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  · field_simp
    ring
  · field_simp
    nlinarith [hd]
  · field_simp
    nlinarith

/-- The exact trace determines the lower coefficient, without a free
trace assigned to the desired result. -/
lemma trace_A_partner (a : ℝ) (Y : SL(2,ℝ)) :
    Matrix.trace (parabolicA a*Y).val=Matrix.trace Y.val+a*Y 1 0 := by
  change Matrix.trace (!![1,a;0,1]*Y.val)=_
  norm_num [Matrix.trace_fin_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

end WP.V5.Spectral.ParabolicPairProof
