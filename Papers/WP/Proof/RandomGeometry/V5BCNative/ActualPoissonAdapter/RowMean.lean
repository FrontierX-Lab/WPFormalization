import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryNoncoboundary.PositiveVariance

/-! Actual one-step martingale input for any genuine Poisson solution.
The conditional-integral identity is derived on the SAME whole-step kernel;
no martingale/variance/limit law is a Source field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.ActualPoissonAdapter
open Common TerminalDictionary SpineKernel StationaryLabelPair StationaryLabelMean
open StationaryLabelL2 StationaryConditionalMean StationaryNoncoboundary

lemma actual_angle_rows_g_integrable (g : SpineType → ℝ) (_hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) :
    ∀ᵐ θ ∂actualStationaryMeasure, Integrable g (actualSpineKernel θ) := by
  have hi : Integrable g actualStationaryMeasure := hL2.integrable (by norm_num)
  have hc : Integrable g (actualSpineKernel ∘ₘ actualStationaryMeasure) := by
    rw [actualSpineKernel_invariant]
    exact hi
  exact (Measure.integrable_comp_iff hc.aestronglyMeasurable).mp hc |>.1

lemma actual_corrected_row_integral (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) :
    ∀ᵐ θ ∂actualStationaryMeasure,
      Integrable (fun s => correctedIncrement g (θ,s)) (actualStepKernel θ) ∧
      (∫ s, correctedIncrement g (θ,s) ∂actualStepKernel θ)=
        conditionalMean θ+(∫ a, g a ∂actualSpineKernel θ)-g θ := by
  filter_upwards [actual_step_rows_integrable,actual_angle_rows_g_integrable g hg hL2] with θ hΔ hgθ
  have hi : Integrable (fun s : SpineStep => g (nextAngle s)) (actualStepKernel θ) := by
    have hm : Integrable g ((actualStepKernel θ).map nextAngle) := by
      rw [actual_step_nextAngle_map]
      exact hgθ
    exact (integrable_map_measure hg.aestronglyMeasurable measurable_nextAngle.aemeasurable).mp hm
  refine ⟨(hΔ.add hi).sub (integrable_const (g θ)),?_⟩
  change (∫ s, stepLabelIncrement s+g (nextAngle s)-g θ ∂actualStepKernel θ)=_
  calc
    _ = (∫ s, stepLabelIncrement s+g (nextAngle s) ∂actualStepKernel θ)-
        ∫ s, g θ ∂actualStepKernel θ := integral_sub (hΔ.add hi) (integrable_const (g θ))
    _ = (∫ s, stepLabelIncrement s ∂actualStepKernel θ)+
        (∫ s, g (nextAngle s) ∂actualStepKernel θ)-g θ := by
      rw [integral_add hΔ hi,integral_const,probReal_univ,one_smul]
    _ = _ := by
      change conditionalMean θ+_ -g θ=conditionalMean θ+_ -g θ
      congr 2
      exact (integral_map measurable_nextAngle.aemeasurable hg.aestronglyMeasurable).symm.trans
        (congrArg (fun μ : Measure SpineType => ∫ a, g a ∂μ) (actual_step_nextAngle_map θ))


/-- A genuine solution g-Pg=m implies the actual row integral is zero. -/
theorem actual_poisson_corrected_row_zero (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure)
    (hP : ∀ᵐ θ ∂actualStationaryMeasure,
      g θ-(∫ a, g a ∂actualSpineKernel θ)=conditionalMean θ) :
    ∀ᵐ θ ∂actualStationaryMeasure,
      Integrable (fun s => correctedIncrement g (θ,s)) (actualStepKernel θ) ∧
        (∫ s, correctedIncrement g (θ,s) ∂actualStepKernel θ)=0 := by
  filter_upwards [actual_corrected_row_integral g hg hL2,hP] with θ hθ hpθ
  exact ⟨hθ.1,by rw [hθ.2];linarith⟩

end WP.V5.Brownian.BC.ActualPoissonAdapter
