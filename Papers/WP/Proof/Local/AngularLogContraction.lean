import Papers.WP.Proof.Local.AngularSummableEnvelope

/-! Removing regularization contracts no more than the absolute original log ratio. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open RootCone SourceTail ProbabilityTheory
open WP.V5.Brownian.SpineCut
open OrdinaryOffspring

theorem log_add_contract {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) (he : 0 < e) :
    |Real.log (a+e) - Real.log (b+e)| ≤ |Real.log a - Real.log b| := by
  have h {x y : ℝ} (hy : 0 < y) (hx : y ≤ x) :
      |Real.log (x+e) - Real.log (y+e)| ≤ |Real.log x - Real.log y| := by
    have hx' := hy.trans_le hx
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (add_pos hy he)
      (add_le_add_left hx e))),abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy hx)),
      ← Real.log_div (by positivity) (by positivity),← Real.log_div hx'.ne' hy.ne']
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) hy]
    nlinarith
  rcases le_total a b with h₁ | h₁
  · rw [abs_sub_comm,abs_sub_comm (Real.log a)]
    exact h ha h₁
  exact h hb h₁

theorem valid_peakPair_open {x : ℝ} {s : SpineStep} (hs : ValidStep x s) :
    (peakPair s).1 ∈ Ioo (0 : ℝ) Real.pi ∧ (peakPair s).2 ∈ Ioo (0 : ℝ) Real.pi :=
  ⟨⟨add_pos hs.1 hs.2.1,(valid_peakPair hs).1.2⟩,hs.2.1,(valid_peakPair hs).2.2⟩

theorem stepLabel_log_difference {x : ℝ} {s : SpineStep} (hs : ValidStep x s) :
    stepLabelIncrement s = 2 * (Real.log (Real.sin (peakPair s).2) -
      Real.log (Real.sin (peakPair s).1)) := by
  obtain ⟨ht,hy⟩ := valid_peakPair_open hs
  unfold stepLabelIncrement
  rw [← Real.log_div (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
    (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']
  rfl

theorem angularStep_bound {e x : ℝ} (he : 0 < e) {s : SpineStep} (hs : ValidStep x s) :
    |angularStep e s| ≤ |stepLabelIncrement s| := by
  obtain ⟨ht,hy⟩ := valid_peakPair_open hs
  have h := log_add_contract (pow_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2) 2)
    (pow_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) 2) he
  rw [Real.log_pow,Real.log_pow,Nat.cast_ofNat,← mul_sub,abs_mul,abs_of_pos (by norm_num :
    (0 : ℝ) < 2)] at h
  rw [stepLabel_log_difference hs,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_sub_comm (Real.log (Real.sin (peakPair s).2))]
  unfold angularStep actualRegularizedLogSine
  rw [sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg (Real.log (Real.sin (peakPair s).1) - Real.log (Real.sin (peakPair s).2))]

theorem angularStep_limit {x : ℝ} {s : SpineStep} (hs : ValidStep x s) :
    Tendsto (fun e => angularStep e s) (𝓝[>] 0) (𝓝 (-stepLabelIncrement s / 2)) := by
  obtain ⟨ht,hy⟩ := valid_peakPair_open hs
  have hi : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  rw [stepLabel_log_difference hs]
  convert (actualRegularizedLogSine_tendsto_original _ hi ht).sub
    (actualRegularizedLogSine_tendsto_original _ hi hy) using 2
  · rfl
  · ring

end WP.V5.Brownian.BC.StationaryLabelPair
