import Papers.WP.Proof.Local.AngularTruncatedSecond

/-! The stationary second-moment difference consists of the angular energy
and precisely one contribution at the start of a new half-angle block. -/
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

def stationaryChange (S : SourceFamily) (e : ℝ) (n : ℕ) :=
  (∫ x, truncatedSecond S e (n+1) x ∂actualStationaryMeasure) -
    ∫ x, truncatedSecond S e n x ∂actualStationaryMeasure

theorem stationaryChange_eq (S : SourceFamily) {e : ℝ} (he : 0 < e) (n : ℕ) :
    stationaryChange S e n =
      2 * angularEnergy e / |Real.cos firstJ₀Zero| -
        (J0 (firstJ₀Zero / 2) ^ 2 / |Real.cos firstJ₀Zero|) * truncatedSecond S e n halfType := by
  have h₁ := angularDrift_integrable he
  have h₂ := angularPotential_sq_integrable he actualStationaryMeasure
  have h₃ := truncatedSecond_integrable S he n actualStationaryMeasure
  have h₄ := halfHazard_integrable.mul_const (truncatedSecond S e n halfType)
  obtain ⟨hi,hv⟩ := stationary_kernel_integral
    (secondRemainder_integrable S he n actualStationaryMeasure)
  have heq : truncatedSecond S e (n+1) = fun x =>
      angularDrift e x + angularPotential e x ^ 2 +
        ∫ y, secondRemainder S e n y ∂actualSpineKernel x := by
    funext x
    rw [truncatedSecond_succ S he,angularDrift,sub_add_cancel]
  have hj : Integrable (fun x => angularDrift e x + angularPotential e x ^ 2)
      actualStationaryMeasure := h₁.add h₂
  have hk : Integrable (fun x => truncatedSecond S e n x -
      halfHazard x * truncatedSecond S e n halfType) actualStationaryMeasure := h₃.sub h₄
  rw [stationaryChange,heq,integral_add hj hi,integral_add h₁ h₂,
    angularDrift_stationary he,hv]
  unfold secondRemainder
  rw [integral_sub hk h₂,integral_sub h₃ h₄,integral_mul_const,halfHazard_mean]
  ring

theorem regularized_second_limit (S : SourceFamily) {e : ℝ} (he : 0 < e)
    (hchange : Tendsto (fun n : ℕ => stationaryChange S e (2*n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => truncatedSecond S e (2*n) halfType) atTop
      (𝓝 (2 * angularEnergy e / J0 (firstJ₀Zero / 2) ^ 2)) := by
  have hc := abs_pos.mpr actual_cos_first_zero_neg.ne
  have hj : 0 < J0 (firstJ₀Zero/2) := by
    have hh := criticalH_native_pos _ halfType.property
    simpa [H,halfType,show firstJ₀Zero * (Real.pi / 2) / Real.pi = firstJ₀Zero / 2 by field_simp]
      using hh
  have ht := ((hchange.const_sub (2 * angularEnergy e / |Real.cos firstJ₀Zero|)).div_const
    (J0 (firstJ₀Zero / 2) ^ 2 / |Real.cos firstJ₀Zero|))
  rw [sub_zero,div_div_div_cancel_right₀ hc.ne'] at ht
  apply ht.congr'
  filter_upwards with n
  rw [stationaryChange_eq S he,sub_sub_cancel]
  exact mul_div_cancel_left₀ _ (by positivity)

end WP.V5.Brownian.BC.StationaryLabelPair
