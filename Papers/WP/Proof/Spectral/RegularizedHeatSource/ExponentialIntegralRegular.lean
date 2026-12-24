import Papers.WP.Proof.Spectral.RegularizedHeatSource.ExponentialIntegralConstant
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact regular part of the exponential integral near its logarithmic
singularity. The integral of a bounded quotient is the analytic germ. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory Real intervalIntegral
open scoped _root_.Topology

private def constantModeKernel (t : ℝ) : ℝ := (1-exp (-t))/t

private theorem constantModeKernel_bounds (t : ℝ) (ht : 0≤t) :
    0≤constantModeKernel t ∧ constantModeKernel t≤1 := by
  have h0 : 0≤1-exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  refine ⟨div_nonneg h0 ht,?_⟩
  by_cases hz : t=0
  · simp [constantModeKernel,hz]
  · apply (div_le_iff₀ (lt_of_le_of_ne ht (Ne.symm hz))).mpr
    linarith [Real.add_one_le_exp (-t)]

private theorem exp_inv_positive_tail_integrable (q : ℝ) (hq : 0<q) :
    IntegrableOn (fun t : ℝ => exp (-t)/t) (Ioi q) := by
  have hp : IntegrableOn (fun t : ℝ=>exp (-t)) (Ioi (0:ℝ)) := by
    simpa only [sub_self,Real.rpow_zero,mul_one] using Real.GammaIntegral_convergent one_pos
  have hm : Measurable (fun t : ℝ => exp (-t)/t) := by fun_prop
  refine ((hp.mono_set (Ioi_subset_Ioi hq.le)).div_const q).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0<t := hq.trans ht
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (Real.exp_pos _).le hq ht.le

private theorem exp_integral_rescale (q : ℝ) (hq : 0<q) :
    (∫ t in Ioi (1:ℝ), exp (-q*t)/t) = ∫ t in Ioi q, exp (-t)/t := by
  have h := integral_comp_mul_left_Ioi' (fun t=>exp (-t)/t) 1 hq
  simp only [smul_eq_mul,mul_one] at h
  rw [←h,←MeasureTheory.integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht0 : 0<t := zero_lt_one.trans ht
  field_simp

private theorem constantModeKernel_interval_integrable :
    IntervalIntegrable constantModeKernel volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (show (0:ℝ)≤1 by norm_num)).2
  have hMeas : Measurable constantModeKernel := by unfold constantModeKernel; fun_prop
  have h1 : IntegrableOn (fun _ : ℝ=>(1:ℝ)) (Ioc (0:ℝ) 1) := integrable_const _
  refine h1.mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (constantModeKernel_bounds t ht.1.le).1]
  exact (constantModeKernel_bounds t ht.1.le).2

/-- The logarithmic singularity has exactly this regular integral part at
positive arguments at most one, with the original Euler constant. -/
theorem exponential_integral_regular_part (q : ℝ) (hq : 0<q) (hq1 : q≤1) :
    (∫ t in Ioi (1:ℝ), exp (-q*t)/t)+log q =
      -Real.eulerMascheroniConstant+∫ t in (0:ℝ)..1, (1-exp (-q*t))/t := by
  let R := constantModeKernel
  let K := (∫ t in Ioi (1:ℝ), exp (-t)/t) - ∫ t in (0:ℝ)..1, R t
  have hInt₀ : IntervalIntegrable R volume 0 1 := constantModeKernel_interval_integrable
  have hRes (q : ℝ) (hq : 0<q) (hq1 : q≤1) :
      IntervalIntegrable R volume 0 q ∧ IntervalIntegrable R volume q 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hq.le,
      intervalIntegrable_iff_integrableOn_Ioc_of_le hq1]
    exact ⟨hInt₀.1.mono_set (Ioc_subset_Ioc_right hq1),hInt₀.1.mono_set (Ioc_subset_Ioc_left hq.le)⟩
  have hPoint (q : ℝ) (hq : 0<q) (hq1 : q≤1) :
      (∫ t in Ioi (1:ℝ), exp (-q*t)/t)+log q =
        K+∫ t in (0:ℝ)..q, R t := by
    rw [exp_integral_rescale q hq]
    have hF := integral_Ioi_sub_Ioi (exp_inv_positive_tail_integrable q hq) hq1
    have hInvI : IntervalIntegrable (fun t : ℝ => t⁻¹) volume q 1 :=
      (continuousOn_id.inv₀ (fun t ht => by
        rw [uIcc_of_le hq1] at ht
        exact (hq.trans_le ht.1).ne')).intervalIntegrable
    have he : (∫ t in q..1, exp (-t)/t) =
        (∫ t in q..1,t⁻¹)-(∫ t in q..1,R t) := by
      rw [←intervalIntegral.integral_sub hInvI (hRes q hq hq1).2]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hq1] at ht
      have ht0 : 0<t := hq.trans_le ht.1
      unfold R constantModeKernel
      field_simp
      ring
    have hInv : (∫ t in q..1,t⁻¹)=-log q := by
      rw [integral_inv_of_pos hq one_pos,one_div,Real.log_inv]
    rw [he,hInv] at hF
    have hSplit := intervalIntegral.integral_add_adjacent_intervals (hRes q hq hq1).1 (hRes q hq hq1).2
    unfold K
    linarith
  have hN : Tendsto (fun q : ℝ => ∫ t in (0:ℝ)..q,R t) (𝓝[Ioi (0:ℝ)] 0) (𝓝 0) := by
    have hVisit : ∀ᶠ q : ℝ in 𝓝[Ioi (0:ℝ)] 0, q∈Ioc (0:ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iic_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht0 ht1
      exact ⟨ht0,ht1⟩
    have hId : Tendsto (fun q : ℝ=>q) (𝓝[Ioi (0:ℝ)] 0) (𝓝 0) := nhdsWithin_le_nhds
    apply squeeze_zero' ?_ ?_ hId
    · filter_upwards [hVisit] with q hq
      exact intervalIntegral.integral_nonneg hq.1.le (fun t ht => (constantModeKernel_bounds t ht.1).1)
    · filter_upwards [hVisit] with q hq
      have hh := intervalIntegral.integral_mono_on hq.1.le (hRes q hq.1 hq.2).1
        (intervalIntegrable_const (c:=(1:ℝ))) (fun t ht => (constantModeKernel_bounds t ht.1).2)
      simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] using hh
  have hK : K=-Real.eulerMascheroniConstant := by
    apply tendsto_nhds_unique _ selberg_exponential_integral_euler_limit
    have hT := hN.const_add K
    rw [add_zero] at hT
    apply hT.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iic_mem_nhds (show (0:ℝ)<1 by norm_num))] with q hq hq1
    exact (hPoint q hq hq1).symm
  rw [hPoint q hq hq1,hK]
  congr 1
  have h := intervalIntegral.smul_integral_comp_mul_left (f:=R) (a:=0) (b:=1) q
  simp only [mul_zero,mul_one,smul_eq_mul] at h
  rw [←h,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  change q*((1-exp (-(q*t)))/(q*t)) = (1-exp (-q*t))/t
  by_cases hz : t=0
  · simp [hz]
  · field_simp

end WP.V5.Stage1.RegularizedHeat
