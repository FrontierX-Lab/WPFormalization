import Papers.WP.Proof.Spectral.MultiplierProperties.Imaginary
import Mathlib
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.MultiplierExistence
  WP.V5.Spectral.MultiplierProperties

lemma second_moment_integrable (b : HuangMultiplier) :
    Integrable (fun u => b.h u * u^2) := integrable_h_mul b _ (by fun_prop)

/-- The literal positive second moment needed at the source F'(0).
This does not assert the still-unproved derivative identity itself. -/
lemma second_moment_pos (b : HuangMultiplier) : 0 < ∫ u, b.h u * u^2 := by
  have hi := second_moment_integrable b
  have hn : ∀ u : ℝ, 0 ≤ b.h u * u^2 := fun u => mul_nonneg (multiplier_h_nonneg b u) (sq_nonneg u)
  have hnonneg : 0 ≤ ∫ u, b.h u * u^2 := integral_nonneg hn
  apply lt_of_le_of_ne hnonneg
  intro heq
  have he : (fun u : ℝ => b.h u*u^2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn) hi).mp heq.symm
  have hu : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have hz : {u : ℝ | u=0}={(0:ℝ)} := by ext u;simp
    rw [hz]
    exact measure_singleton (0:ℝ)
  have hz : b.h =ᵐ[volume] 0 := by
    filter_upwards [he,hu] with u he hu
    change b.h u*u^2=0 at he
    change b.h u=0
    exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero _ hu)
  have hh := integral_congr_ae hz
  have hm : (∫ u, b.h u)=1 := b.integral_h
  simp only [Pi.zero_apply,integral_zero] at hh
  rw [hm] at hh
  norm_num at hh

#print axioms second_moment_integrable
#print axioms second_moment_pos
end WP.V5.Spectral.ActualMovingTests
