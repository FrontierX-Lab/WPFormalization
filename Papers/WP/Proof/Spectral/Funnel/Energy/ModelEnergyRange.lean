import Papers.WP.Proof.Spectral.Funnel.Energy.LiteralWaistLift
import Papers.WP.Proof.Spectral.Hecke.ClassicalEstimates

/-! The actual scalar model range follows by elementary algebra from the
ONE existing precisely sourced Soares exponent input. No energy map is chosen. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next

theorem actual_model_energy_range : ModelEnergyRange := by
  intro s
  have hw := source_waist_parameter_gt_two s.val s.property
  obtain ⟨hlo,hhi⟩ := hecke_exponent_estimates.2.2.2.1 _ hw
  change 0 < heckeExponent (2*Real.cosh (s.val/4))*(1-heckeExponent (2*Real.cosh (s.val/4))) ∧
    heckeExponent (2*Real.cosh (s.val/4))*(1-heckeExponent (2*Real.cosh (s.val/4))) < 1/4
  constructor
  · exact mul_pos (by linarith) (sub_pos.mpr hhi)
  · have hsq := pow_pos (sub_pos.mpr hlo) 2
    nlinarith

end WP.V5.Spectral.FunnelEnergyProof
