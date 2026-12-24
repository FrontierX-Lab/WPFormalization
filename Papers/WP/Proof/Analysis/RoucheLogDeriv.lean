import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-! The boundary-integral step of Rouché's theorem, from an actual branch of
`log (f / g)` on the circle.  No zero-counting or Rouché theorem is assumed. -/
noncomputable section

namespace WP.Analysis

open Complex Metric

/-- The strict Rouché inequality places the quotient in the slit plane. -/
theorem quotient_mem_slitPlane_of_norm_sub_lt {a b : ℂ}
    (h : ‖a - b‖ < ‖b‖) : a / b ∈ Complex.slitPlane := by
  have hb : b ≠ 0 := by
    intro hb
    have := h
    simp only [hb, sub_zero, norm_zero] at this
    exact (not_lt_of_ge (norm_nonneg a)) this
  have hd : ‖(a - b) / b‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hb)]
    exact h
  have hq : 1 + (a - b) / b = a / b := by field_simp; ring
  simpa only [hq] using Complex.mem_slitPlane_of_norm_lt_one hd

/-- Entire functions have continuous logarithmic derivatives wherever they are nonzero. -/
theorem continuousOn_logDeriv_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set ℂ} (hn : ∀ z ∈ s, f z ≠ 0) : ContinuousOn (logDeriv f) s := by
  change ContinuousOn (fun z => deriv f z / f z) s
  exact hf.deriv.continuous.continuousOn.div hf.continuous.continuousOn hn

/-- Rouché's boundary inequality equates the logarithmic-derivative integrals
when both functions are analytic in a neighborhood of the boundary. -/
theorem circleIntegral_logDeriv_eq_of_norm_sub_lt_on
    (f g : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hf : AnalyticOnNhd ℂ f (Metric.sphere c R))
    (hg : AnalyticOnNhd ℂ g (Metric.sphere c R))
    (hboundary : ∀ z ∈ Metric.sphere c R, ‖f z - g z‖ < ‖g z‖) :
    circleIntegral (logDeriv f) c R = circleIntegral (logDeriv g) c R := by
  have hgn : ∀ z ∈ Metric.sphere c R, g z ≠ 0 := by
    intro z hz hzero
    have := hboundary z hz
    simp only [hzero, sub_zero, norm_zero] at this
    exact (not_lt_of_ge (norm_nonneg (f z))) this
  have hfn : ∀ z ∈ Metric.sphere c R, f z ≠ 0 := by
    intro z hz hzero
    simpa [hzero] using hboundary z hz
  have hint : circleIntegral (fun z => logDeriv f z - logDeriv g z) c R = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt hR
      (f := fun z => Complex.log (f z / g z))
    intro z hz
    have hfd := (hf z hz).differentiableAt
    have hgd := (hg z hz).differentiableAt
    have hd := (hfd.div hgd (hgn z hz)).hasDerivAt.clog
      (quotient_mem_slitPlane_of_norm_sub_lt (hboundary z hz))
    change HasDerivAt (fun z => Complex.log (f z / g z))
      (logDeriv (fun z => f z / g z) z) z at hd
    rw [logDeriv_fun_div z (hfn z hz) (hgn z hz) hfd hgd] at hd
    exact hd.hasDerivWithinAt
  have continuousOnLogDeriv (F : ℂ → ℂ)
      (hF : AnalyticOnNhd ℂ F (Metric.sphere c R))
      (hn : ∀ z ∈ Metric.sphere c R, F z ≠ 0) :
      ContinuousOn (logDeriv F) (Metric.sphere c R) := by
    intro z hz
    exact ((hF z hz).deriv.continuousAt.div (hF z hz).continuousAt
      (hn z hz)).continuousWithinAt
  rw [circleIntegral.integral_sub
    ((continuousOnLogDeriv f hf hfn).circleIntegrable hR)
    ((continuousOnLogDeriv g hg hgn).circleIntegrable hR)] at hint
  exact sub_eq_zero.mp hint

/-- Rouché's logarithmic-derivative identity for entire functions. -/
theorem circleIntegral_logDeriv_eq_of_norm_sub_lt
    (f g : ℂ → ℂ) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (c : ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hboundary : ∀ z ∈ Metric.sphere c R, ‖f z - g z‖ < ‖g z‖) :
    circleIntegral (logDeriv f) c R = circleIntegral (logDeriv g) c R :=
  circleIntegral_logDeriv_eq_of_norm_sub_lt_on f g c R hR
    (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z) hboundary

end WP.Analysis
