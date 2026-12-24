import Papers.WP.Proof.Spectral.Funnel.WaistLogarithmic.Scalar

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.WaistLog
open Real

lemma one_sub_exponential_lower (sigma S s : ℝ) (hsigma : 0<sigma)
    (hs : 0<s) (hS : s≤S) :
    sigma*s/(1+sigma*S) ≤ 1-exp (-sigma*s) := by
  have hden : 0<1-exp (-sigma*s) := sub_pos.mpr
    (exp_lt_one_iff.mpr (by nlinarith))
  have ht : 0<sigma*s := mul_pos hsigma hs
  have h := exp_reciprocal_bound (sigma*s) ht
  rw [←neg_mul] at h
  have h := (div_le_iff₀ hden).mp h
  have hbig : 0<1+sigma*S := by nlinarith
  apply (div_le_iff₀ hbig).mpr
  have hh : (1+sigma*s)*(1-exp (-sigma*s)) ≤ (1+sigma*S)*(1-exp (-sigma*s)) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hden.le
  nlinarith

lemma logarithm_upper (sigma S s : ℝ) (hsigma : 0<sigma)
    (hs : 0<s) (hS : s≤S) :
    -log (1-exp (-sigma*s)) ≤ |log ((1+sigma*S)/sigma)|+|log s| := by
  have hS0 : 0<S := hs.trans_le hS
  have hK : 0<(1+sigma*S)/sigma := by positivity
  have hsmall : 0<s/((1+sigma*S)/sigma) := div_pos hs hK
  have hden : 0<1-exp (-sigma*s) := sub_pos.mpr
    (exp_lt_one_iff.mpr (by nlinarith))
  have hl := log_le_log hsmall (show s/((1+sigma*S)/sigma)≤1-exp (-sigma*s) from by
    convert one_sub_exponential_lower sigma S s hsigma hs hS using 1; field_simp)
  rw [log_div hs.ne' hK.ne'] at hl
  have h1 := le_abs_self (log ((1+sigma*S)/sigma))
  have h2 := neg_le_abs (log s)
  linarith

/-- Explicit source-uniform constant; no smallness of S is imposed. -/
def waistLogConstant (sigma S : ℝ) : ℝ :=
  2*(1/sigma+|log ((1+sigma*S)/sigma)|+1)

lemma waist_log_constant_pos (sigma S : ℝ) (hsigma : 0<sigma) :
    0<waistLogConstant sigma S := by
  unfold waistLogConstant
  positivity

lemma logarithmic_scalar_bound (sigma S s : ℝ) (hsigma : 0<sigma)
    (hs : 0<s) (hS : s≤S) :
    2*(s*exp (-sigma*s)/(1-exp (-sigma*s))-log (1-exp (-sigma*s))) ≤
      waistLogConstant sigma S*(1+|log s|) := by
  have hg := geometric_resolvent_bound sigma s hsigma hs
  have hl := logarithm_upper sigma S s hsigma hs hS
  have ha : 0≤|log ((1+sigma*S)/sigma)| := abs_nonneg _
  have hb : 0≤|log s| := abs_nonneg _
  have hc : 0≤1/sigma := by positivity
  unfold waistLogConstant
  nlinarith [mul_nonneg hc hb,mul_nonneg ha hb]

end WP.V5.Spectral.WaistLog
