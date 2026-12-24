import Papers.WP.Proof.Analysis.FiniteBlaschkeBound
import Papers.WP.Proof.Analysis.AnalyticLogBound

/-! The original growth assumption forces the normalized finite zero-free
Blaschke factor to have a logarithm tending to zero on every fixed compact set. -/
noncomputable section
namespace WP.Analysis
open Metric Complex

/-- A uniform square-root bound on normalized logarithms of the actual finite
Blaschke factors. The factors and logarithms are both constructed here. -/
theorem sqrt_growth_exists_blaschke_log
    (f : ℂ → ℂ) (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hgrowth : ∀ z : ℂ, ‖f z‖ ≤ A * Real.exp (B * Real.sqrt ‖z‖)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      (∀ z ∈ sphere (0 : ℂ) R, f z ≠ 0) →
      ∃ g h : ℂ → ℂ, ECanonicalDecomp f g R ∧
        DifferentiableOn ℂ h (ball 0 R) ∧ h 0 = 0 ∧
        (∀ z ∈ ball (0 : ℂ) R, Complex.exp (h z) = g z / g 0) ∧
        ∀ z ∈ ball (0 : ℂ) R,
          ‖h z‖ ≤ 2 * (C * Real.sqrt R) * ‖z‖ / (R - ‖z‖) := by
  let C := |Real.log A - Real.log ‖f 0‖| + B
  have hC : 0 < C := add_pos_of_nonneg_of_pos (abs_nonneg _) hB
  refine ⟨C, hC, ?_⟩
  intro R hR hboundary
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  let M := A * Real.exp (B * Real.sqrt R)
  have hMpos : 0 < M := mul_pos hA (Real.exp_pos _)
  obtain ⟨g, hdec, hg, hg0⟩ := exists_ecanonicalDecomp_norm_bounds f hf hf0 R M hRpos
    hboundary (fun z hz => by simpa only [mem_sphere_zero_iff_norm.mp hz] using hgrowth z)
  have hlogbound : ∀ z ∈ ball (0 : ℂ) R,
      Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ C * Real.sqrt R := by
    intro z hz
    have hgz : 0 < ‖g z‖ := norm_pos_iff.mpr (hdec.ne_zero z (ball_subset_closedBall hz))
    have hgf : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0
    have hlz : Real.log ‖g z‖ ≤ Real.log M := Real.log_le_log hgz (hg z (ball_subset_closedBall hz))
    have hl0 : Real.log ‖f 0‖ ≤ Real.log ‖g 0‖ := Real.log_le_log hgf hg0
    have hlogM : Real.log M = Real.log A + B * Real.sqrt R := by
      dsimp [M]
      rw [Real.log_mul hA.ne' (Real.exp_ne_zero _), Real.log_exp]
    have hsr : 1 ≤ Real.sqrt R := by simpa using Real.sqrt_le_sqrt hR
    have hab := le_abs_self (Real.log A - Real.log ‖f 0‖)
    have hmul := le_mul_of_one_le_right (abs_nonneg (Real.log A - Real.log ‖f 0‖)) hsr
    dsimp [C]
    rw [hlogM] at hlz
    nlinarith
  obtain ⟨h, hdiff, hzero, hexp, hbound⟩ := exists_normalized_analytic_log_ball_bound g R
    (C * Real.sqrt R) hRpos (mul_pos hC (Real.sqrt_pos.mpr hRpos))
    (hdec.analyticOnNhd.differentiableOn.mono ball_subset_closedBall)
    (fun z hz => hdec.ne_zero z (ball_subset_closedBall hz)) hlogbound
  exact ⟨g, h, hdec, hdiff, hzero, hexp, hbound⟩

end WP.Analysis
