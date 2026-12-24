import Papers.WP.Proof.Spectral.Funnel.Word.FunnelIntegerPowers

/-! Literal complex-coordinate action of the SAME parabolic matrices. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.FunnelWordProof
open scoped UpperHalfPlane MatrixGroups

lemma parabolicA_coe_smul (t : ℝ) (z : ℍ) :
    ((parabolicA t • z : ℍ) : ℂ)=(z:ℂ)+(t:ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  unfold parabolicA
  norm_num

lemma parabolicB_coe_smul (t : ℝ) (z : ℍ) :
    ((parabolicB t • z : ℍ) : ℂ)=(z:ℂ)/(1-(t:ℂ)*(z:ℂ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  unfold parabolicB
  norm_num
  congr 1
  ring

lemma parabolicA_zpow_coe_smul (w : ℝ) (m : ℤ) (z : ℍ) :
    ((parabolicA w^m • z : ℍ) : ℂ)=(z:ℂ)+((m:ℝ)*w:ℝ) := by
  rw [parabolicA_zpow, parabolicA_coe_smul]

lemma parabolicB_zpow_coe_smul (w : ℝ) (m : ℤ) (z : ℍ) :
    ((parabolicB w^m • z : ℍ) : ℂ)=(z:ℂ)/(1-((m:ℝ)*w:ℝ)*(z:ℂ)) := by
  rw [parabolicB_zpow, parabolicB_coe_smul]

end WP.V5.Spectral.FunnelPingPongProof
