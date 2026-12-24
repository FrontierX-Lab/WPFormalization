import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The Euler constant in the Abelian passage from the geometric heat
integral to the ordinary Selberg derivative. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory Real
open scoped _root_.Topology

private theorem integrable_exp_log_positive :
    IntegrableOn (fun x : ℝ => exp (-x)*log x) (Ioi (0:ℝ)) := by
  let f (x : ℝ) := exp (-x)*log x
  have hMeas : Measurable f := by dsimp [f]; fun_prop
  have hNear : IntegrableOn f (Ioc (0:ℝ) 1) := by
    have h := (intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1)).1
    refine h.norm.mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change ‖exp (-x)*log x‖ ≤ ‖log x‖
    have hnear : exp (-x)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le)
    rw [norm_mul,Real.norm_eq_abs (exp (-x)),abs_of_pos (Real.exp_pos _)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hnear (norm_nonneg (log x))
  have hFar : IntegrableOn f (Ioi (1:ℝ)) := by
    have hg : IntegrableOn (fun x => exp (-x)*x) (Ioi (0:ℝ)) := by
      simpa only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] using Real.GammaIntegral_convergent (s:=2) two_pos
    refine (hg.mono_set (Ioi_subset_Ioi zero_le_one)).mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0<x := zero_lt_one.trans hx
    have hl : 0≤log x := Real.log_nonneg hx.le
    rw [show f x=exp (-x)*log x from rfl,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hl)]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hx0]) (Real.exp_pos _).le
  rw [←Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  exact ⟨hNear,hFar⟩

private theorem integral_exp_log_euler :
    (∫ t in Ioi (0:ℝ), exp (-t)*log t) = -Real.eulerMascheroniConstant := by
  have hE : Complex.GammaIntegral =ᶠ[𝓝 (1:ℂ)] Complex.Gamma := by
    have hne : {z : ℂ | 0<z.re} ∈ 𝓝 (1:ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hne] with s hs
    exact (Complex.Gamma_eq_integral hs).symm
  have hD := (Complex.hasDerivAt_GammaIntegral (s:=1) (by norm_num)).congr_of_eventuallyEq hE.symm
  have h := hD.unique Complex.hasDerivAt_Gamma_one
  have hp := congrArg Complex.re h
  simpa only [sub_self,Complex.cpow_zero,one_mul,←Complex.ofReal_mul,integral_complex_ofReal,
    Complex.ofReal_re,Complex.neg_re,mul_comm (Real.log _)] using hp

private theorem exp_integral_shift_identity (q : ℝ) (hq : 0<q) :
    (∫ t in Ioi (1:ℝ), exp (-q*t)/t) + log q =
      (∫ u in Ioi q, exp (-u)*log u) + (1-exp (-q))*log q := by
  let K (t : ℝ) := exp (-t)*log t
  let f (t : ℝ) := exp (-t)/t
  have hK : IntegrableOn K (Ioi q) := integrable_exp_log_positive.mono_set (Ioi_subset_Ioi hq.le)
  have hf : IntegrableOn f (Ioi q) := by
    have hp : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi (0:ℝ)) := by
      simpa only [sub_self,Real.rpow_zero,mul_one] using Real.GammaIntegral_convergent one_pos
    have hMeas : Measurable f := by dsimp [f]; fun_prop
    refine ((hp.mono_set (Ioi_subset_Ioi hq.le)).div_const q).mono' hMeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0<t := hq.trans ht
    rw [show f t=exp (-t)/t from rfl,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hq ht.le
  have hDeriv (t : ℝ) (ht : t∈Ici q) : HasDerivAt K (f t-K t) t := by
    have ht0 : 0<t := hq.trans_le ht
    have hE := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have hD := hE.mul (Real.hasDerivAt_log ht0.ne')
    change HasDerivAt (Real.exp ∘ Neg.neg * Real.log) (f t-K t) t
    convert hD using 1
    simp only [f,K,Function.comp_apply,div_eq_mul_inv]
    ring
  have hiD : IntegrableOn (fun t => f t-K t) (Ioi q) := hf.sub hK
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (fun t ht => hDeriv t (Set.mem_Ici.mpr ht.le)) hiD hK
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hDeriv hiD ht
  rw [integral_sub hf hK] at hi
  have hS : (∫ t in Ioi (1:ℝ), exp (-q*t)/t) = ∫ t in Ioi q, f t := by
    have h := integral_comp_mul_left_Ioi f 1 hq
    simp only [mul_one,smul_eq_mul] at h
    calc
      _ = q*(∫ t in Ioi (1:ℝ), f (q*t)) := by
        rw [←integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have ht0 : 0<t := zero_lt_one.trans ht
        dsimp [f]
        field_simp
      _ = q*(q⁻¹*(∫ t in Ioi q,f t)) := by rw [h]
      _ = _ := by rw [←mul_assoc,mul_inv_cancel₀ hq.ne',one_mul]

  rw [hS]
  dsimp [K] at hi
  linarith

/-- The exact exponentially damped constant mode yields −γ, with no
unspecified order-one term. This is the constant in (V.16). -/
theorem selberg_exponential_integral_euler_limit :
    Tendsto (fun q : ℝ => (∫ t in Ioi (1:ℝ), exp (-q*t)/t) + log q)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  let G (q : ℝ) := ∫ t in Ioi q, exp (-t)*log t
  have hG : Tendsto G (𝓝[Ioi (0:ℝ)] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
    have h := (integrable_exp_log_positive.continuousWithinAt_Ici_primitive_Ioi).mono Ioi_subset_Ici_self
    rw [ContinuousWithinAt] at h
    rwa [integral_exp_log_euler] at h
  have hZ : Tendsto (fun q : ℝ => (1-exp (-q))*log q) (𝓝[Ioi (0:ℝ)] 0) (𝓝 0) := by
    have hMul := (Real.continuous_mul_log.continuousAt (x:=(0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simp only [zero_mul] at hMul
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.1 hMul ε hε] with q hq hεq
    have hq0 : 0<q := hq
    rw [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq0.le)))]
    have hb : 1-exp (-q)≤q := by linarith [Real.add_one_le_exp (-q)]
    have hc : q*|log q| < ε := by simpa only [Real.dist_eq,sub_zero,abs_mul,abs_of_pos hq0] using hεq
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_lt hc
  have h := hG.add hZ
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (exp_integral_shift_identity q hq).symm

end WP.V5.Stage1.RegularizedHeat
