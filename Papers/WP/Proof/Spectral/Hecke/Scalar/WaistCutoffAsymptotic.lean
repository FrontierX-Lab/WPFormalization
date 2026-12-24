import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistThresholdInverse
import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistLeadingLimit
/-! The original sInf waist cutoff has its full right-neighborhood-of-zero
logarithmic asymptotic, using only its actual scalar threshold equation. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.HeckeScalarProof
open Set Filter Real WP.V5.Task2.CriticalMoving WP.V5.Spectral.HeckeProfileProof
open scoped Topology

lemma waist_threshold_scale_tendsto (a:ℝ) :
    Tendsto (fun c:ℝ => a*c^2) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun c:ℝ => a*c^2) (𝓝[>] 0) (𝓝 (a*(0:ℝ)^2)) :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).tendsto.mono_left nhdsWithin_le_nhds
  simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using h

lemma actual_waist_cutoff_tendsto_atTop (a:ℝ) (ha:0 < a) :
    Tendsto (edgeWaistCutoff a) (𝓝[>] 0) atTop := by
  have hSmall := waist_threshold_scale_tendsto a
  have hDomain : ∀ᶠ c:ℝ in 𝓝[>] 0,a*c^2 < 1/4 :=
    (tendsto_order.mp hSmall).2 (1/4) (by norm_num)
  have hcpos : ∀ᶠ c:ℝ in 𝓝[>] 0,0 < c := self_mem_nhdsWithin
  apply tendsto_atTop.2
  intro M
  have hAtM : ∀ᶠ c:ℝ in 𝓝[>] 0,a*c^2 < waistProfile (max M 0) :=
    (tendsto_order.mp hSmall).2 _ (waistProfile_positive _)
  filter_upwards [hcpos,hDomain,hAtM] with c hc hd hm
  have hCut := actual_waist_threshold_exact a c ha hc hd
  by_contra! hCM
  have he := waistProfile_strictAntiOn.antitoneOn hCut.1.le (le_max_right M 0)
    (hCM.le.trans (le_max_left M 0))
  rw [hCut.2] at he
  linarith

lemma actual_waist_cutoff_log_asymptotic (a:ℝ) (ha:0 < a) :
    Tendsto (fun c:ℝ => edgeWaistCutoff a c-(4*log (1/c)-2*log a))
      (𝓝[>] 0) (𝓝 0) := by
  have hLead := actual_waist_leading_limit.comp (actual_waist_cutoff_tendsto_atTop a ha)
  have hLog : Tendsto (fun c:ℝ => 2*log (waistProfile (edgeWaistCutoff a c)*exp (edgeWaistCutoff a c/2)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_apply,log_one,mul_zero] using (hLead.log (by norm_num : (1:ℝ)≠0)).const_mul 2
  apply hLog.congr'
  have hDomain := (tendsto_order.mp (waist_threshold_scale_tendsto a)).2 (1/4) (by norm_num)
  have hcpos : ∀ᶠ c:ℝ in 𝓝[>] 0,0 < c := self_mem_nhdsWithin
  filter_upwards [hcpos,hDomain] with c hc hd
  have hEq := (actual_waist_threshold_exact a c ha hc hd).2
  rw [log_mul (waistProfile_positive _).ne' (exp_ne_zero _),log_exp,hEq,
    log_mul ha.ne' (pow_ne_zero 2 hc.ne'),log_pow,log_div one_ne_zero hc.ne',log_one]
  ring

theorem edge_waist_bound_proved (a : ℝ) (ha : 0 < a) :
    (∀ c : ℝ, 0 < c → a * c ^ 2 < 1 / 4 →
      0 < edgeWaistCutoff a c ∧
      heckeDeficit (2 * cosh (edgeWaistCutoff a c / 4)) = a * c ^ 2) ∧
    Tendsto (fun c : ℝ => edgeWaistCutoff a c - (4 * log (1 / c) - 2 * log a))
      (𝓝[>] 0) (𝓝 0) := by
  exact ⟨fun c hc ht => actual_waist_threshold_exact a c ha hc ht,actual_waist_cutoff_log_asymptotic a ha⟩

end WP.V5.Spectral.HeckeScalarProof
