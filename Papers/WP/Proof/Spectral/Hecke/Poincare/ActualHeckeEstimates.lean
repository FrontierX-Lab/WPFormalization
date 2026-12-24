import Papers.WP.Proof.Spectral.Hecke.Poincare.WidthTwoCriticalLower
import Papers.WP.Proof.Spectral.Hecke.Poincare.HeckeLargeWidth

/-! Complete original critical-exponent estimates, including the inequality
with its prescribed coefficient of the inverse-width term. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Filter Set
open scoped Topology

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving

theorem actual_heckeExponent_strictAntiOn : StrictAntiOn heckeExponent (Ici (2:ℝ)) := by
  intro w hw v _ hwv
  have hw' : 2 ≤ w := hw
  rcases hw'.eq_or_lt with rfl|hw₁
  · rw [heckeExponent_two_eq_one]
    exact hecke_exponent_lt_one hwv
  · exact hecke_exponent_strictly_decreases hw₁ hwv

theorem actual_heckeExponent_continuousOn : ContinuousOn heckeExponent (Ici (2:ℝ)) := by
  intro w hw
  have hw' : 2 ≤ w := hw
  rcases hw'.eq_or_lt with rfl|hw₁
  · exact heckeExponent_continuousWithinAt_two
  · exact (hecke_exponent_continuousAt hw₁).continuousWithinAt

#print axioms actual_heckeExponent_strictAntiOn
#print axioms actual_heckeExponent_continuousOn

end WP.V5.Spectral.HeckePoincareProof
