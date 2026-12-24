import Papers.WP.Proof.Spectral.Hecke.Scalar.EdgeTailEstimate
import Papers.WP.Proof.Spectral.Hecke.Scalar.PowerLogIntegrability
/-! Integrability is proved for the literal profile residual, rather than
assumed from an asymptotic label or an integral equality. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real MeasureTheory WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

lemma actual_edge_residual_integrable :
    IntegrableOn (fun y:ℝ => edgeProfile y-(1+y)⁻¹) (Ici 0) := by
  obtain ⟨C,Y,hC,hY,hTail⟩ := actual_edge_profile_tail
  let Z := max Y (exp 1+4)
  have hCont : ContinuousOn (fun y:ℝ => edgeProfile y-(1+y)⁻¹) (Ici 0) :=
    edgeProfile_continuousOn.sub ((continuousOn_const.add continuousOn_id).inv₀ (fun y hy => by change 1+y≠0;linarith [show (0:ℝ) ≤ y from hy]))
  apply integrableOn_Ici_of_power_log_tail _ hCont (C+1) Z (by positivity)
  intro y hy
  have hyY : Y ≤ y := (le_max_left _ _).trans hy
  have hyZ : exp 1+4 ≤ y := (le_max_right _ _).trans hy
  have hyp : 0 < y := by linarith [exp_pos (1:ℝ)]
  have hy1 : 1 ≤ y := by linarith [exp_pos (1:ℝ)]
  have hlog1 : 1 ≤ log y := (le_log_iff_exp_le hyp).mpr (by linarith)
  have hsy : 0 < sqrt y := sqrt_pos.mpr hyp
  have hsyle : sqrt y ≤ y := (sqrt_le_left hyp.le).mpr (by nlinarith)
  have hGap : |y⁻¹-(1+y)⁻¹|=1/(y*(1+y)) := by
    rw [show y⁻¹-(1+y)⁻¹=1/(y*(1+y)) by field_simp;ring,abs_of_nonneg (by positivity)]
  have hGapBound : |y⁻¹-(1+y)⁻¹| ≤ y^(-(3/2:ℝ))*log y := by
    rw [hGap,inverse_three_halves y hyp]
    calc
      _ ≤ 1/(y*sqrt y) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left (by linarith : sqrt y ≤ 1+y) hyp.le)
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog1 (by positivity : 0 ≤ 1/(y*sqrt y))
  calc
    _ ≤ |edgeProfile y-y⁻¹|+|y⁻¹-(1+y)⁻¹| := abs_sub_le _ _ _
    _ ≤ C*y^(-(3/2:ℝ))*log y+y^(-(3/2:ℝ))*log y := add_le_add (hTail y hyY) hGapBound
    _ = _ := by ring

theorem edge_model_tail_proved :
    (∃ C Y : ℝ, 0 < C ∧ 1 < Y ∧ ∀ y : ℝ, Y ≤ y →
      |edgeProfile y - y⁻¹| ≤ C * y ^ (-(3 / 2 : ℝ)) * log y) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y → edgeProfile y ≤ C / (1 + y)) ∧
    IntegrableOn (fun y : ℝ => edgeProfile y - (1 + y)⁻¹) (Ici 0) := by
  exact ⟨actual_edge_profile_tail,actual_edge_profile_majorant,actual_edge_residual_integrable⟩

end WP.V5.Spectral.HeckeScalarProof
