import Papers.WP.Proof.Analysis.AnalyticLogBall
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Bounds on a normalized holomorphic logarithm

Borel–Carathéodory turns an upper bound on the logarithmic norm of a
nonvanishing holomorphic function into an explicit bound on its normalized
holomorphic logarithm. A square-root growth bound then gives a vanishing
majorant at each fixed point as the disk radius tends to infinity.
-/

noncomputable section
namespace WP.Analysis
open Complex Metric Set Filter
open scoped Topology

/-- Borel–Carathéodory applied to a normalized holomorphic logarithm. -/
theorem exists_normalized_analytic_log_ball_bound (g : ℂ → ℂ) (R D : ℝ)
    (hR : 0 < R) (hD : 0 < D)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R))
    (hne : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0)
    (hbound : ∀ z ∈ ball (0 : ℂ) R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ D) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball (0 : ℂ) R) ∧ h 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) R, Complex.exp (h z) = g z / g 0) ∧
      ∀ z ∈ ball (0 : ℂ) R, ‖h z‖ ≤ 2 * D * ‖z‖ / (R - ‖z‖) := by
  obtain ⟨h, hh, hh0, hexp⟩ := exists_normalized_analytic_log_ball g R hR hg hne
  have hzero : (0 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR
  have hre (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) :
      (h z).re = Real.log ‖g z‖ - Real.log ‖g 0‖ := by
    have hn := congrArg (fun w : ℂ => Real.log ‖w‖) (hexp z hz)
    simpa only [Complex.norm_exp, Real.log_exp, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr (hne z hz))
        (norm_ne_zero_iff.mpr (hne 0 hzero))] using hn
  refine ⟨h, hh, hh0, hexp, fun z hz => ?_⟩
  apply Complex.borelCaratheodory_zero hD hh _ hR hz hh0
  intro w hw
  change (h w).re ≤ D
  rw [hre w hw]
  exact hbound w hw

/-- Away from the boundary, square-root growth gives an inverse-square-root
majorant for the normalized logarithm. -/
theorem log_ball_bound_le_sqrt_rate (C R ρ D : ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hρ : 0 ≤ ρ) (hsep : 2 * ρ ≤ R) (hD : D ≤ C * Real.sqrt R) :
    2 * D * ρ / (R - ρ) ≤ 4 * C * ρ / Real.sqrt R := by
  have hden : 0 < R - ρ := by linarith
  have hsqrt : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  calc
    _ ≤ 2 * (C * Real.sqrt R) * ρ / (R - ρ) := by
      apply div_le_div_of_nonneg_right _ hden.le
      nlinarith [mul_le_mul_of_nonneg_right hD hρ]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hden hsqrt).2
      calc
        2 * (C * Real.sqrt R) * ρ * Real.sqrt R =
            2 * C * ρ * (Real.sqrt R) ^ 2 := by ring
        _ = 2 * C * ρ * R := by rw [Real.sq_sqrt hR.le]
        _ ≤ 4 * C * ρ * (R - ρ) := by
          nlinarith [mul_nonneg (mul_nonneg hC hρ) (sub_nonneg.mpr hsep)]

/-- The preceding scalar majorant tends to zero for fixed `C` and `ρ`. -/
theorem tendsto_log_ball_sqrt_majorant (C ρ : ℝ) :
    Tendsto (fun R : ℝ => 4 * C * ρ / Real.sqrt R) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using
    Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul (4 * C * ρ)

end WP.Analysis
