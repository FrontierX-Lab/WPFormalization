import Papers.WP.Proof.Spectral.Huang.FiniteCauchy.ContourChoice
import Papers.WP.Proof.Spectral.Huang.Polynomial.BumpDictionary
import Papers.WP.Proof.Spectral.Hecke.Scalar.WaistProfileBasics
import Papers.WP.Proof.Spectral.Huang.Mean.MultiplierWindow.Kernel

/-! The ACTUAL model point x_s, including strict physical endpoints and
the exact original energy multiplier. No chosen eta/measure is a field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelDistribution
open MeasureTheory Set Complex Filter CriticalCountProof CriticalMeanProof ShiftedFourier ActualResolvent ModelCauchy ModelZeta FiniteCauchy
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology

def modelPoint (b : HuangBump) (s : ℝ) : ℝ := (sourceMultiplierF b (modelExponent s : ℂ)).re

lemma actual_multiplier_one (b : HuangBump) : (sourceMultiplierF b ((1 : ℝ) : ℂ)).re=huangMultiplierA b := by
  rw [actual_source_multiplier_real_cosh]
  unfold huangMultiplierA
  apply integral_congr_ae
  filter_upwards [] with u
  congr 2
  ring

lemma actual_multiplier_half_re (b : HuangBump) : (sourceMultiplierF b ((1/2 : ℝ) : ℂ)).re=1 := by
  norm_num only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, source_multiplier_half, Complex.one_re]

lemma actual_multiplier_strict (b : HuangBump) (delta sigma : ℝ)
    (hd : 1/2 ≤ delta) (hds : delta < sigma) :
    (sourceMultiplierF b (delta : ℂ)).re < (sourceMultiplierF b (sigma : ℂ)).re := by
  obtain ⟨L,hL,hbound⟩ := (bump_convolution_compact b).isCompact.isBounded.exists_pos_norm_le
  have hs : ∀ x : ℝ, L < |x| → huangBumpConvolution b x=0 := by
    intro x hx
    by_contra hn
    have hh := hbound x (subset_tsupport _ (show x ∈ Function.support (huangBumpConvolution b) from hn))
    rw [Real.norm_eq_abs] at hh
    exact not_le_of_gt hx hh
  let M := bumpMultiplier b L hL hs (bump_convolution_integral_one b)
  have hlink (t : ℝ) : M.imaginaryValue (t-1/2)=(sourceMultiplierF b (t : ℂ)).re := by
    rw [actual_source_multiplier_real_cosh]
    rfl
  have hh := MultiplierProperties.imaginaryValue_lt M (a := delta-1/2) (c := sigma-1/2)
    (by linarith) (by linarith)
  rwa [hlink, hlink] at hh

lemma model_point_continuous (b : HuangBump) : Continuous (modelPoint b) := by
  have hc : Continuous (fun s : ℝ => (modelExponent s : ℂ)) :=
    Complex.continuous_ofReal.comp actual_model_exponent_continuous
  exact Complex.continuous_re.comp ((source_multiplier_entire b).continuousOn.comp_continuous hc (fun _ => mem_univ _))

lemma model_point_mem (b : HuangBump) (s : ℝ) : modelPoint b s ∈ Icc 1 (huangMultiplierA b) := by
  have hd := actual_model_exponent_mem s
  have hlo := source_multiplier_monotone b (1/2) (modelExponent s) le_rfl hd.1
  have hup := source_multiplier_monotone b (modelExponent s) 1 hd.1 hd.2
  rw [actual_multiplier_half_re] at hlo
  rw [actual_multiplier_one] at hup
  exact ⟨hlo,hup⟩

lemma model_point_physical (b : HuangBump) (s : ℝ) (hs : 0 < s) :
    modelPoint b s ∈ Ioo 1 (huangMultiplierA b) := by
  have hd := hecke_exponent_estimates.2.2.2.1 _ (FunnelPingPongProof.source_waist_parameter_gt_two s hs)
  change 1/2 < modelExponent s ∧ modelExponent s < 1 at hd
  have hlo := actual_multiplier_strict b (1/2) (modelExponent s) le_rfl hd.1
  have hup := actual_multiplier_strict b (modelExponent s) 1 hd.1.le hd.2
  rw [actual_multiplier_half_re] at hlo
  rw [actual_multiplier_one] at hup
  exact ⟨hlo,hup⟩

lemma model_point_zero (b : HuangBump) : modelPoint b 0=huangMultiplierA b := by
  unfold modelPoint modelExponent
  norm_num only [zero_div, Real.cosh_zero, mul_one, hecke_exponent_estimates.1]
  exact actual_multiplier_one b

lemma model_point_eq_exceptional_multiplier (b : HuangBump) (s : ℝ) :
    modelPoint b s=exceptionalMultiplier b (modelEnergy s) := by
  have hd := actual_model_exponent_mem s
  have he : (1/4 : ℝ)-modelEnergy s=(modelExponent s-1/2)^2 := by
    unfold modelEnergy modelExponent
    ring
  have hsqrt : Real.sqrt ((1/4 : ℝ)-modelEnergy s)=modelExponent s-1/2 := by
    rw [he, Real.sqrt_sq_eq_abs, abs_of_nonneg (by linarith [hd.1])]
  unfold modelPoint exceptionalMultiplier
  rw [actual_source_multiplier_real_cosh, hsqrt]

lemma model_point_tendsto_one (b : HuangBump) : Tendsto (modelPoint b) atTop (𝓝 1) := by
  have hd : Tendsto modelExponent atTop (𝓝 (1/2 : ℝ)) :=
    hecke_exponent_estimates.2.2.2.2.1.comp HeckeScalarProof.waist_coordinate_tendsto_atTop
  have hc : Continuous (fun t : ℝ => (sourceMultiplierF b (t : ℂ)).re) :=
    Complex.continuous_re.comp ((source_multiplier_entire b).continuousOn.comp_continuous
      Complex.continuous_ofReal (fun _ => mem_univ _))
  have hh := hc.continuousAt.tendsto.comp hd
  rw [actual_multiplier_half_re] at hh
  unfold modelPoint
  simpa only [Function.comp_def] using hh

/-- The model tail beyond a GENUINELY chosen physical waist cutoff lies
below every q>1. This will be combined with an enlarged actual H cutoff. -/
theorem model_tail_below (b : HuangBump) (q : ℝ) (hq : 1 < q) :
    ∃ S : ℝ, 0 < S ∧ ∀ s : ℝ, S ≤ s → modelPoint b s < q := by
  have hh := (tendsto_order.mp (model_point_tendsto_one b)).2 q hq
  obtain ⟨S,hS⟩ := eventually_atTop.mp hh
  refine ⟨max S 1, by positivity, ?_⟩
  intro s hs
  exact hS s ((le_max_left S 1).trans hs)

end WP.V5.Spectral.ModelDistribution
