import Papers.WP.Proof.Analysis.PsiAnalyticFactors
import Mathlib

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter Asymptotics
open scoped Topology

lemma critical_sqrt_tendsto_zero :
    Tendsto (fun x : ℝ => Real.sqrt (1-x/xCritical)) (𝓝[<] xCritical) (𝓝 0) := by
  have hxc : xCritical ≠ 0 := Analysis.xCritical_pos_parameter.ne'
  have hc : ContinuousAt (fun x : ℝ => Real.sqrt (1-x/xCritical)) xCritical := by fun_prop
  simpa only [div_self hxc,sub_self,Real.sqrt_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds

lemma critical_unit_pullback (v F : ℝ → ℝ) (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (he : ∀ t ∈ Ioo (0 : ℝ) ε, v (xCritical*(1-t^2))*t^(2*n) = F t) :
    ∀ᶠ x : ℝ in 𝓝[<] xCritical,
      0 < 1-x/xCritical ∧ v x*(1-x/xCritical)^n = F (Real.sqrt (1-x/xCritical)) := by
  have hs := critical_sqrt_tendsto_zero.eventually (eventually_lt_nhds hε)
  filter_upwards [self_mem_nhdsWithin,hs] with x hx ht
  have hxc := Analysis.xCritical_pos_parameter
  have hδ : 0 < 1-x/xCritical := sub_pos.mpr ((div_lt_one hxc).mpr hx)
  have hsq := Real.sq_sqrt hδ.le
  have hroot : xCritical*(1-(Real.sqrt (1-x/xCritical))^2) = x := by
    rw [hsq]
    field_simp
    ring
  have htr := he (Real.sqrt (1-x/xCritical)) ⟨Real.sqrt_pos.mpr hδ,ht⟩
  rw [hroot,pow_mul,hsq] at htr
  exact ⟨hδ,htr⟩

lemma critical_unit_relative_error (v F : ℝ → ℝ) (n : ℕ) (ε c : ℝ)
    (hε : 0 < ε) (hF : AnalyticAt ℝ F 0) (hF0 : F 0 = c) (hc : c ≠ 0)
    (he : ∀ t ∈ Ioo (0 : ℝ) ε, v (xCritical*(1-t^2))*t^(2*n) = F t) :
    (fun x : ℝ => v x/(c/(1-x/xCritical)^n)-1) =O[𝓝[<] xCritical]
      (fun x => Real.sqrt (1-x/xCritical)) := by
  have ho := (hF.differentiableAt.isBigO_sub).comp_tendsto critical_sqrt_tendsto_zero
  rw [hF0] at ho
  simp only [Function.comp_def,sub_zero] at ho
  have hod := ho.const_mul_left c⁻¹
  apply hod.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [critical_unit_pullback v F n ε hε he] with x hx
  rw [←hx.2]
  field_simp [hc,(pow_pos hx.1 n).ne']

lemma critical_unit_power_bound (v F : ℝ → ℝ) (n : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hF : AnalyticAt ℝ F 0)
    (he : ∀ t ∈ Ioo (0 : ℝ) ε, v (xCritical*(1-t^2))*t^(2*n) = F t) :
    v =O[𝓝[<] xCritical] (fun x : ℝ => (1-x/xCritical)⁻¹^n) := by
  have ho := (hF.continuousAt.isBigO_one ℝ).comp_tendsto critical_sqrt_tendsto_zero
  have hm := ho.mul (isBigO_refl (fun x : ℝ => (1-x/xCritical)⁻¹^n) (𝓝[<] xCritical))
  simp only [Function.comp_def,one_mul] at hm
  apply hm.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [critical_unit_pullback v F n ε hε he] with x hx
  rw [←hx.2]
  simp only [mul_assoc,←mul_pow,mul_inv_cancel₀ hx.1.ne',one_pow,mul_one]

end WP.HigherOrder.V5
