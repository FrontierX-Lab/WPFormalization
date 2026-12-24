import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# The exponentially damped Frullani integral

The joint difference of two exponentials divided by `t` is integrable on the
positive half-line. Its integral is the logarithm of the ratio of the positive
rates. Integrability is proved before invoking Mathlib's Frullani theorem.
-/

noncomputable section
namespace WP.Analysis
open Real Set MeasureTheory Filter
open scoped Topology

/-- An exponential majorant for the quotient, when the rates are ordered. -/
theorem abs_exp_neg_sub_exp_neg_div_le (p q t : ℝ) (hpq : p ≤ q) (ht : 0 < t) :
    |(exp (-p * t) - exp (-q * t)) / t| ≤ (q - p) * exp (-p * t) := by
  have hnonneg : 0 ≤ exp (-p * t) - exp (-q * t) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    nlinarith
  have hprod : exp (-p * t) * exp (-(q - p) * t) = exp (-q * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (-(q - p) * t)) (Real.exp_pos (-p * t)).le
  rw [hprod] at h
  rw [abs_div, abs_of_nonneg hnonneg, abs_of_pos ht]
  apply (div_le_iff₀ ht).2
  nlinarith

private theorem integrableOn_exp_neg_sub_exp_neg_div_of_le (p q : ℝ)
    (hp : 0 < p) (hpq : p ≤ q) :
    IntegrableOn (fun t : ℝ => (exp (-p * t) - exp (-q * t)) / t) (Ioi 0) := by
  have hmajor := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hp) 0).const_mul (q - p)
  have hcont : ContinuousOn (fun t : ℝ => (exp (-p * t) - exp (-q * t)) / t)
      (Ioi 0) := by
    apply ContinuousOn.div
    · fun_prop
    · exact continuousOn_id
    · intro t ht
      exact ne_of_gt ht
  apply hmajor.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact abs_exp_neg_sub_exp_neg_div_le p q t hpq ht

/-- The Frullani integrand is integrable as a combined expression for any two
positive exponential decay rates. -/
theorem integrableOn_exp_neg_sub_exp_neg_div (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => (exp (-p * t) - exp (-q * t)) / t) (Ioi 0) := by
  rcases le_total p q with hpq | hqp
  · exact integrableOn_exp_neg_sub_exp_neg_div_of_le p q hp hpq
  · apply (integrableOn_exp_neg_sub_exp_neg_div_of_le q p hq hqp).neg.congr
    filter_upwards with t
    dsimp
    ring

/-- The exponential specialization of Frullani's formula, with integrability
established above rather than assumed. -/
theorem integral_Ioi_exp_neg_sub_exp_neg_div (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (∫ t in Ioi 0, (exp (-p * t) - exp (-q * t)) / t) = log (q / p) := by
  have hf : Continuous (fun t : ℝ => exp (-t)) := by fun_prop
  have h0 : Tendsto (fun t : ℝ => exp (-t)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hf.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hinf : Tendsto (fun t : ℝ => exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hfun : (fun t : ℝ => t⁻¹ • (exp (-(p * t)) - exp (-(q * t)))) =
      (fun t : ℝ => (exp (-p * t) - exp (-q * t)) / t) := by
    funext t
    simp only [smul_eq_mul, neg_mul, div_eq_mul_inv]
    ring
  have hi : IntegrableOn (fun t : ℝ => t⁻¹ • (exp (-(p * t)) - exp (-(q * t))))
      (Ioi 0) := by
    rw [hfun]
    exact integrableOn_exp_neg_sub_exp_neg_div p q hp hq
  have h := Frullani.integral_Ioi_eq
    (hf.continuousOn.locallyIntegrableOn measurableSet_Ioi) hp hq h0 hinf hi
  rw [hfun] at h
  simpa only [smul_eq_mul, sub_zero, mul_one] using h

end WP.Analysis
