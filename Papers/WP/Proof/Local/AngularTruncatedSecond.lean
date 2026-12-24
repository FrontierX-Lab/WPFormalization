import Papers.WP.Proof.Local.AngularTruncatedMean
import Papers.WP.Proof.Local.AngularStationaryMoment

/-! A second-moment recursion on the original source, with the half-cut term removed. -/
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

theorem measurable_truncatedSecond (S : SourceFamily) {e : ℝ} (he : 0 < e) (n : ℕ) :
    Measurable (truncatedSecond S e n) :=
  ((measurable_truncatedReward he n).pow_const 2).stronglyMeasurable.integral_kernel.measurable

theorem truncatedSecond_integrable (S : SourceFamily) {e : ℝ} (he : 0 < e) (n : ℕ)
    (μ : Measure SpineType) [IsFiniteMeasure μ] :
    Integrable (truncatedSecond S e n) μ := by
  obtain ⟨C,_,hC⟩ := truncatedReward_bound he
  apply Integrable.of_bound (measurable_truncatedSecond S he n).aestronglyMeasurable
    (((n+1 : ℝ)*C)^2)
  filter_upwards with x
  have h (ω : Trajectory) : ‖truncatedReward e n ω ^ 2‖ ≤ ((n+1 : ℝ)*C)^2 := by
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC n ω) _
  simp only [truncatedSecond]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := sourceKernel S x) (Eventually.of_forall h)

theorem angularPotential_sq_integrable {e : ℝ} (he : 0 < e) (μ : Measure SpineType)
    [IsFiniteMeasure μ] : Integrable (fun x => angularPotential e x ^ 2) μ := by
  obtain ⟨C,_,hf,_,_⟩ := angular_potential_bounds he
  apply Integrable.of_bound ((measurable_angularPotential he).pow_const 2).aestronglyMeasurable
    (C^2)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf x) _

def secondRemainder (S : SourceFamily) (e : ℝ) (n : ℕ) (x : SpineType) :=
  truncatedSecond S e n x - halfHazard x * truncatedSecond S e n halfType -
    angularPotential e x ^ 2

theorem measurable_secondRemainder (S : SourceFamily) {e : ℝ} (he : 0 < e) (n : ℕ) :
    Measurable (secondRemainder S e n) :=
  ((measurable_truncatedSecond S he n).sub (measurable_halfHazard.mul_const _)).sub
    ((measurable_angularPotential he).pow_const 2)

theorem secondRemainder_integrable (S : SourceFamily) {e : ℝ} (he : 0 < e) (n : ℕ)
    (μ : Measure SpineType) [IsFiniteMeasure μ] :
    Integrable (secondRemainder S e n) μ := by
  have hi : Integrable halfHazard μ := by
    apply Integrable.of_bound measurable_halfHazard.aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (halfHazard_mem x).1]
    exact (halfHazard_mem x).2
  exact ((truncatedSecond_integrable S he n μ).sub (hi.mul_const _)).sub
    (angularPotential_sq_integrable he μ)

theorem truncatedSecond_succ (S : SourceFamily) {e : ℝ} (he : 0 < e) (n : ℕ)
    (x : SpineType) :
    truncatedSecond S e (n+1) x =
      (∫ s, compensatedStep e s ^ 2 ∂actualStepKernel x) +
        ∫ y, secondRemainder S e n y ∂actualSpineKernel x := by
  have hi := secondRemainder_integrable S he n (actualSpineKernel x)
  rw [← actual_step_nextAngle_map] at hi ⊢
  have hm := (measurable_secondRemainder S he n).aestronglyMeasurable
    (μ := (actualStepKernel x).map nextAngle)
  have hj : Integrable (fun s => secondRemainder S e n (nextAngle s)) (actualStepKernel x) :=
    (integrable_map_measure hm measurable_nextAngle.aemeasurable).mp hi
  rw [integral_map measurable_nextAngle.aemeasurable hm,
    ← integral_add (compensatedStep_integrable he _).2 hj]
  refine (source_split_real S x
    (g := fun p => extendReward e (truncatedReward e n) p ^ 2)
    ((measurable_extendReward he (measurable_truncatedReward he n)).pow_const 2)
    (truncatedReward_integrable he (n+1) _).2).trans ?_
  apply integral_congr_ae
  filter_upwards with s
  rw [extendReward_square S he,secondRemainder]
  ring

end WP.V5.Brownian.BC.StationaryLabelPair
