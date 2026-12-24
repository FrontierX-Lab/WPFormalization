import Mathlib

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.CoefficientIdentification
open Filter

theorem polynomial_exp_decay_eventually (a K : ℝ) (ha : 0 < a)
    (hK : 0 ≤ K) (q : ℕ) :
    ∀ᶠ g : ℕ in atTop,
      K * (g : ℝ)^q * Real.exp (-a * (g : ℝ)) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q:ℝ) a ha).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim : Tendsto (fun g : ℕ => K*(g:ℝ)^q*Real.exp (-a*(g:ℝ))) atTop (nhds 0) := by
    simpa only [Function.comp_apply,Real.rpow_natCast,mul_zero,mul_assoc] using h.const_mul K
  filter_upwards [(Metric.tendsto_nhds.1 hlim) 1 zero_lt_one] with g hg
  have hn : 0 ≤ K*(g:ℝ)^q*Real.exp (-a*(g:ℝ)) := by positivity
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg hn] using hg.le

end WP.V5.Spectral.CoefficientIdentification
