import Papers.WP.Proof.Local.AngularStationaryIntegral

/-! Average the conditional variance after cancellation of the two ratio terms. -/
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
open ProbabilityTheory

def angularDrift (e : ℝ) (x : SpineType) :=
  (∫ s, compensatedStep e s ^ 2 ∂actualStepKernel x) - angularPotential e x ^ 2

theorem angularDrift_integrable {e : ℝ} (he : 0 < e) :
    Integrable (angularDrift e) actualStationaryMeasure := by
  obtain ⟨C,_,hp,_,hc⟩ := angular_potential_bounds he
  have hm : StronglyMeasurable (fun x => ∫ s, compensatedStep e s ^ 2 ∂actualStepKernel x) :=
    ((measurable_compensatedStep he).pow_const 2).stronglyMeasurable.integral_kernel
  apply Integrable.of_bound
    (hm.sub ((measurable_angularPotential he).pow_const 2).stronglyMeasurable).aestronglyMeasurable
    (C^2+C^2)
  filter_upwards with x
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_integral_le_integral_norm _).trans ?_
    have hb (s : SpineStep) : ‖compensatedStep e s ^ 2‖ ≤ C^2 := by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc s) _
    have hi := (compensatedStep_integrable he (actualStepKernel x)).2.norm
    simpa using integral_mono hi (integrable_const (C^2)) hb
  · rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp x) _

theorem angularDrift_stationary {e : ℝ} (he : 0 < e) :
    (∫ x, angularDrift e x ∂actualStationaryMeasure) =
      2 * angularEnergy e / |Real.cos firstJ₀Zero| := by
  have hr := ratioOnType_sq_integrable he actualStationaryMeasure
  obtain ⟨hi,hv⟩ := stationary_kernel_integral hr
  have hd := angularDrift_integrable he
  have ht : tailEnergy e = fun x => angularDrift e x -
      (∫ y, ratioOnType e y ^ 2 ∂actualSpineKernel x) + ratioOnType e x ^ 2 := by
    funext x
    unfold angularDrift
    rw [compensatedStep_second x he]
    ring
  have hh : Integrable (fun x => angularDrift e x -
      (∫ y, ratioOnType e y ^ 2 ∂actualSpineKernel x)) actualStationaryMeasure :=
    hd.sub hi
  rw [← stationary_tailEnergy he, ht,integral_add hh hr,integral_sub hd hi,hv]
  ring

end WP.V5.Brownian.BC.StationaryLabelPair
