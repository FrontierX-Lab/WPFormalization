import Papers.WP.Proof.Local.AngularDifferenceBound

/-! Only the geometrically unlikely uncut paths contribute to the stationary change. -/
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

theorem geometric_cut_error {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (C : ℝ) :
    Tendsto (fun n : ℕ => q^n * (2 * (((↑(2*n) : ℝ)+2)*C)^2)) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq hq'
  have h₂ := tendsto_pow_const_mul_const_pow_of_lt_one 2 hq hq'
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  have ht := ((h₂.add (h₁.const_mul 2)).add h₀).mul_const (8*C^2)
  simp only [mul_zero,zero_add,zero_mul] at ht
  apply ht.congr'
  filter_upwards with n
  push_cast
  ring

theorem stationaryChange_tendsto (S : SourceFamily) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n : ℕ => stationaryChange S e (2*n)) atTop (𝓝 0) := by
  obtain ⟨q,hq,hq',ht⟩ := actual_cut_geometric_tail
  obtain ⟨C,hC,hb⟩ := truncatedReward_bound he
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (geometric_cut_error hq hq' C)
  intro n
  rw [stationaryChange,← integral_sub (truncatedSecond_integrable S he (2*n+1) _)
    (truncatedSecond_integrable S he (2*n) _)]
  have hp (x : SpineType) :
      ‖truncatedSecond S e (2*n+1) x - truncatedSecond S e (2*n) x‖ ≤
        q^n * (2 * (((↑(2*n) : ℝ)+2)*C)^2) := by
    rw [Real.norm_eq_abs]
    apply (truncation_difference_small S he hC hb (2*n) x).trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht x (S x) n)
    simpa only [measureReal_def,Nat.cast_mul,Nat.cast_ofNat,
      ENNReal.toReal_ofReal (pow_nonneg hq n)] using hh
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := actualStationaryMeasure) (Eventually.of_forall hp)

theorem half_truncated_limit (S : SourceFamily) {e : ℝ} (he : 0 < e) :
    Tendsto (fun n : ℕ => truncatedSecond S e (2*n) halfType) atTop
      (𝓝 (2 * angularEnergy e / J0 (firstJ₀Zero / 2) ^ 2)) :=
  regularized_second_limit S he (stationaryChange_tendsto S he)

end WP.V5.Brownian.BC.StationaryLabelPair
