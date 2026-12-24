import Papers.WP.Proof.Analysis.UniformTaylorRemainder

/-! An even difference eliminates the leading odd error on the saddle circle. -/

noncomputable section
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
namespace WP.Analysis

theorem saddle_even_remainder (f : ℂ → ℂ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 r))
    (hb : ∀ z ∈ Metric.sphere (0 : ℂ) r, ‖f z‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ r / 2) :
    ‖f z + f (-z) - (f 0 + f 0)‖ ≤ 4 * M * (‖z‖ / r) ^ 2 := by
  have hp := complex_taylor_remainder_bound f r M hr hM hf hb 2 z hz
  have hn := complex_taylor_remainder_bound f r M hr hM hf hb 2 (-z) (by rwa [norm_neg])
  have hc : WP.coeff f 0 = f 0 := by simp [WP.coeff]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,hc,pow_zero,pow_one,
    mul_one,norm_neg] at hp hn
  have ha := (norm_add_le _ _).trans (add_le_add hp hn)
  convert ha using 1
  · congr 1
    ring
  ring

end WP.Analysis
