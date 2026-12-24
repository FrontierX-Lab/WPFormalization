import Papers.WP.Proof.Local.AngularStepPotential

/-! The compensated first moment and the exact correction in the conditional variance. -/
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

theorem compensatedStep_integrable {e : ℝ} (he : 0 < e) (μ : Measure SpineStep)
    [IsFiniteMeasure μ] :
    Integrable (compensatedStep e) μ ∧ Integrable (fun s => compensatedStep e s ^ 2) μ := by
  obtain ⟨C,_,_,_,hC⟩ := angular_potential_bounds he
  have hm := measurable_compensatedStep he
  constructor
  · exact Integrable.of_bound hm.aestronglyMeasurable C
      (Eventually.of_forall fun s => (Real.norm_eq_abs _).trans_le (hC s))
  · apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (C^2)
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC s) _

theorem compensatedStep_mean (x : SpineType) {e : ℝ} (he : 0 < e) :
    (∫ s, compensatedStep e s ∂actualStepKernel x) = angularPotential e x := by
  let c := actualRegularizedLogSine e x - potentialCenter e
  have hi := (compensatedStep_integrable he (actualStepKernel x)).1
  have h : (∫ s, compensatedStep e s - c ∂actualStepKernel x) =
      actualRegularizedPoissonRatio e x := by
    refine Eq.trans ?_ (angular_row_moments x he).1
    rw [actualStepKernel_apply]
    apply integral_congr_ae
    filter_upwards [SourceConstruction.spineStep_ae_valid x] with s hs
    rw [compensatedStep_decomposition hs e x,add_sub_cancel_right]
  rw [integral_sub hi (integrable_const c),integral_const,probReal_univ,one_smul] at h
  unfold angularPotential
  dsimp only [c] at h
  linarith

def ratioOnType (e : ℝ) (x : SpineType) := actualRegularizedPoissonRatio e x

theorem measurable_ratioOnType {e : ℝ} (he : 0 < e) : Measurable (ratioOnType e) :=
  (measurable_actualRegularizedPoissonRatio he).comp measurable_subtype_coe

theorem ratioOnType_sq_integrable {e : ℝ} (he : 0 < e) (μ : Measure SpineType)
    [IsFiniteMeasure μ] : Integrable (fun x => ratioOnType e x ^ 2) μ := by
  obtain ⟨C,_,hC⟩ := actualRegularizedPoissonRatio_bounded he
  apply Integrable.of_bound ((measurable_ratioOnType he).pow_const 2).aestronglyMeasurable (C^2)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC x x.property) _

theorem compensatedStep_second (x : SpineType) {e : ℝ} (he : 0 < e) :
    (∫ s, compensatedStep e s ^ 2 ∂actualStepKernel x) - angularPotential e x ^ 2 =
      tailEnergy e x + (∫ y, ratioOnType e y ^ 2 ∂actualSpineKernel x) -
        ratioOnType e x ^ 2 := by
  let c := actualRegularizedLogSine e x - potentialCenter e
  obtain ⟨hi,hi₂⟩ := compensatedStep_integrable he (actualStepKernel x)
  have hr := ratioOnType_sq_integrable he (actualSpineKernel x)
  rw [← actual_step_nextAngle_map] at hr ⊢
  have hm := ((measurable_ratioOnType he).pow_const (2 : ℕ)).aestronglyMeasurable
    (μ := (actualStepKernel x).map nextAngle)
  have hy := (integrable_map_measure hm measurable_nextAngle.aemeasurable).mp hr
  have h : (∫ s, compensatedStep e s ^ 2 - 2*c * compensatedStep e s + c^2 -
      ratioOnType e (nextAngle s) ^ 2 ∂actualStepKernel x) = tailEnergy e x := by
    refine Eq.trans ?_ (angular_row_moments x he).2
    rw [actualStepKernel_apply]
    apply integral_congr_ae
    filter_upwards [SourceConstruction.spineStep_ae_valid x] with s hs
    rw [compensatedStep_decomposition hs e x]
    unfold ratioOnType continuingRatio
    rw [nextAngle_valid hs]
    dsimp only [c]
    ring
  have hc := hi.const_mul (2*c)
  have hd : Integrable (fun s => compensatedStep e s ^ 2 - 2*c * compensatedStep e s)
      (actualStepKernel x) := hi₂.sub hc
  have ht : Integrable (fun s => compensatedStep e s ^ 2 - 2*c * compensatedStep e s + c^2)
      (actualStepKernel x) := hd.add (integrable_const _)
  change Integrable (fun s => ratioOnType e (nextAngle s) ^ 2) _ at hy
  rw [integral_sub ht hy,
    integral_add hd (integrable_const (c^2)),integral_sub hi₂ hc,
    integral_const_mul,compensatedStep_mean x he,integral_const,probReal_univ,one_smul] at h
  rw [integral_map measurable_nextAngle.aemeasurable hm, ← h]
  have hc' : angularPotential e x = c + ratioOnType e x := by
    unfold angularPotential ratioOnType
    dsimp only [c]
    ring
  rw [hc']
  ring

end WP.V5.Brownian.BC.StationaryLabelPair
