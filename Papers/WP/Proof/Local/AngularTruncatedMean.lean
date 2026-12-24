import Papers.WP.Proof.Local.AngularTruncatedBlock

/-! The truncated, compensated first moment does not depend on the truncation depth. -/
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

theorem truncatedReward_mean (S : SourceFamily) {e : ℝ} (he : 0 < e) (n : ℕ)
    (x : SpineType) :
    (∫ ω, truncatedReward e n ω ∂sourceKernel S x) = angularPotential e x := by
  induction n generalizing x with
  | zero =>
    exact (source_first_real S x (measurable_compensatedStep he)
      (truncatedReward_integrable he 0 _).1).trans (compensatedStep_mean x he)
  | succ n ih =>
    refine (source_split_real S x
      (measurable_extendReward he (measurable_truncatedReward he n))
      (truncatedReward_integrable he (n+1) _).1).trans ?_
    rw [← compensatedStep_mean x he]
    apply integral_congr_ae
    filter_upwards with s
    have hi := (truncatedReward_integrable he n (sourceKernel S (nextAngle s))).1
    change (∫ ω, angularStep e s + keepBeforeHalf (truncatedReward e n) (nextAngle s) ω
      ∂sourceKernel S (nextAngle s)) = _
    rw [integral_add (integrable_const _) (keepBeforeHalf_integrable hi (nextAngle s)),
      keepBeforeHalf_integral S (nextAngle s) hi,ih,ih,angularPotential_half,
      mul_zero,sub_zero,integral_const,probReal_univ,one_smul]
    rfl

def truncatedSecond (S : SourceFamily) (e : ℝ) (n : ℕ) (x : SpineType) :=
  ∫ ω, truncatedReward e n ω ^ 2 ∂sourceKernel S x

theorem extendReward_square (S : SourceFamily) {e : ℝ} (he : 0 < e) (n : ℕ)
    (s : SpineStep) :
    (∫ ω, extendReward e (truncatedReward e n) (s,ω) ^ 2 ∂sourceKernel S (nextAngle s)) =
      compensatedStep e s ^ 2 - angularPotential e (nextAngle s) ^ 2 +
        (truncatedSecond S e n (nextAngle s) -
          halfHazard (nextAngle s) * truncatedSecond S e n halfType) := by
  let x := nextAngle s
  let f := truncatedReward e n
  let μ := sourceKernel S x
  obtain ⟨hi,hi₂⟩ := truncatedReward_integrable he n μ
  have hk : Integrable (keepBeforeHalf f x) μ := keepBeforeHalf_integrable hi x
  have hk₂ : Integrable (fun ω => keepBeforeHalf f x ω ^ 2) μ := by
    simp_rw [keepBeforeHalf_sq]
    exact keepBeforeHalf_integrable hi₂ x
  have hu := keepBeforeHalf_integral S x hi
  rw [truncatedReward_mean S he,truncatedReward_mean S he,angularPotential_half,
    mul_zero,sub_zero] at hu
  have hv := keepBeforeHalf_integral S x hi₂
  change (∫ ω, (angularStep e s + keepBeforeHalf f x ω)^2 ∂μ) = _
  have hcross : Integrable (fun ω => 2 * angularStep e s * keepBeforeHalf f x ω) μ :=
    hk.const_mul _
  have hadd : Integrable (fun ω => angularStep e s ^ 2 +
      2 * angularStep e s * keepBeforeHalf f x ω) μ := (integrable_const _).add hcross
  simp_rw [add_sq]
  rw [integral_add hadd hk₂,integral_add (integrable_const _) hcross,
    integral_const,probReal_univ,one_smul,integral_const_mul]
  simp_rw [keepBeforeHalf_sq]
  dsimp only [μ,f]
  rw [hu,hv]
  unfold compensatedStep truncatedSecond
  dsimp only [x]
  ring

end WP.V5.Brownian.BC.StationaryLabelPair
