import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.WaistLog
open Real

lemma exp_reciprocal_bound (t : ℝ) (ht : 0<t) :
    t/(1-exp (-t)) ≤ 1+t := by
  have hden : 0<1-exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  apply (div_le_iff₀ hden).mpr
  have h := add_one_le_exp t
  have hp := mul_le_mul_of_nonneg_right h (exp_pos (-t)).le
  have he : exp t*exp (-t)=1 := by rw [←exp_add];simp
  rw [he] at hp
  nlinarith

lemma repetition_reciprocal_bound (s : ℝ) (hs : 0<s) (k : ℕ) :
    s/(1-exp (-((k+1:ℕ):ℝ)*s)) ≤ s+1/((k+1:ℕ):ℝ) := by
  have hk : 0<((k+1:ℕ):ℝ) := by positivity
  have ht : 0<((k+1:ℕ):ℝ)*s := mul_pos hk hs
  have h := exp_reciprocal_bound (((k+1:ℕ):ℝ)*s) ht
  have he : -(((k+1:ℕ):ℝ)*s) = -((k+1:ℕ):ℝ)*s := by ring
  rw [he] at h
  have hm := mul_le_mul_of_nonneg_left h (inv_pos.mpr hk).le
  convert hm using 1 <;> field_simp
  ring

lemma geometric_first_sum (q : ℝ) (hq0 : 0≤q) (hq1 : q<1) :
    HasSum (fun k:ℕ=>q^(k+1)) (q/(1-q)) := by
  convert (hasSum_geometric_of_lt_one hq0 hq1).mul_left q using 1
  · funext k
    rw [pow_succ']
  · ring

lemma logarithmic_majorant_sum (s q : ℝ) (hq0 : 0≤q) (hq1 : q<1) :
    HasSum (fun k:ℕ=>(s+1/((k+1:ℕ):ℝ))*q^(k+1))
      (s*q/(1-q)-log (1-q)) := by
  have hlog := hasSum_pow_div_log_of_abs_lt_one (x:=q) (by rwa [abs_of_nonneg hq0])
  convert ((geometric_first_sum q hq0 hq1).mul_left s).add hlog using 1
  · funext k
    push_cast
    ring
  · ring

lemma geometric_resolvent_bound (sigma s : ℝ) (hsigma : 0<sigma) (hs : 0<s) :
    s*exp (-sigma*s)/(1-exp (-sigma*s)) ≤ 1/sigma := by
  have hden : 0<1-exp (-sigma*s) := sub_pos.mpr
    (exp_lt_one_iff.mpr (by nlinarith))
  apply (div_le_iff₀ hden).mpr
  have h := add_one_le_exp (sigma*s)
  have hp := mul_le_mul_of_nonneg_right h (exp_pos (-sigma*s)).le
  have he : exp (sigma*s)*exp (-sigma*s)=1 := by rw [←exp_add];simp
  rw [he] at hp
  rw [div_mul_eq_mul_div,one_mul]
  apply (le_div_iff₀ hsigma).mpr
  nlinarith

end WP.V5.Spectral.WaistLog
