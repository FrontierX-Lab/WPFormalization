import Papers.WP.Proof.Local.AngularHalfDomination

/-! Uniform fourth moments at every deterministic time on the original half-angle spine. -/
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
open StationaryPath StationaryLabelL2 FixedStartTail
open WP.Probability.SpineClassicalProposal

def stepFourth (i : ℕ) (ω : Trajectory) := |stepLabelIncrement (ω i)| ^ 4

theorem stepFourth_measurable (i : ℕ) : Measurable (stepFourth i) :=
  (measurable_actual_step_increment.comp (measurable_pi_apply i)).abs.pow_const 4

theorem stepFourth_control (S : SourceFamily) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ, Integrable (stepFourth i) (sourceKernel S halfType) ∧
      (∫ ω, stepFourth i ω ∂sourceKernel S halfType) ≤ C := by
  obtain ⟨c,hc,hd⟩ := halfSource_domination S
  let f (s : SpineStep) := |stepLabelIncrement s| ^ 4
  have hf : Measurable f := measurable_actual_step_increment.abs.pow_const 4
  have hi : Integrable f (c • stationaryStepLaw) :=
    (actual_full_step_increment_abs_pow_integrable 4).smul_measure hc
  have hn (s : SpineStep) : 0 ≤ f s := pow_nonneg (abs_nonneg _) _
  refine ⟨_, integral_nonneg (μ := c • stationaryStepLaw) hn, ?_⟩
  intro i
  have hm : Measurable (fun ω : Trajectory => ω i) := measurable_pi_apply i
  have ht := hi.mono_measure (hd i)
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mp ht,?_⟩
  have hu := integral_mono_measure (hd i) (Eventually.of_forall hn) hi
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable] at hu
  exact hu

def fourthWeight (i : ℕ) := 1 / ((i : ℝ)+1) ^ 2

theorem fourthWeight_nonneg (i : ℕ) : 0 ≤ fourthWeight i := by
  unfold fourthWeight
  positivity

theorem fourthWeight_summable : Summable fourthWeight := by
  have hs := (Real.summable_one_div_nat_pow (p := 2)).mpr (by decide)
  unfold fourthWeight
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr hs

def fourthSum (ω : Trajectory) :=
  ∑ i ∈ Finset.range (cutLength ω), fourthWeight i * stepFourth i ω

theorem measurable_fourthSum : Measurable fourthSum :=
  measurable_range_sum cutLength measurable_cutLength
    (fun i ω => fourthWeight i * stepFourth i ω)
    (fun i => (stepFourth_measurable i).const_mul _)

theorem fourthSum_integrable (S : SourceFamily) :
    Integrable fourthSum (sourceKernel S halfType) := by
  obtain ⟨C,hC,hi⟩ := stepFourth_control S
  let μ := sourceKernel S halfType
  let f (i : ℕ) (ω : Trajectory) := fourthWeight i * stepFourth i ω
  have hn (i : ℕ) (ω : Trajectory) : 0 ≤ f i ω :=
    mul_nonneg (fourthWeight_nonneg i) (pow_nonneg (abs_nonneg _) _)
  have hm (i : ℕ) : Measurable (fun ω => ENNReal.ofReal (f i ω)) :=
    ((stepFourth_measurable i).const_mul (fourthWeight i)).ennreal_ofReal
  apply (lintegral_ofReal_ne_top_iff_integrable measurable_fourthSum.aestronglyMeasurable
    (Eventually.of_forall fun ω => Finset.sum_nonneg (fun i _ => hn i ω))).mp
  apply ne_of_lt
  calc
    _ ≤ ∫⁻ ω, ∑' i, ENNReal.ofReal (f i ω) ∂μ := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal (∑ i ∈ Finset.range (cutLength ω), f i ω) ≤ _
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hn i ω)]
      exact ENNReal.summable.sum_le_tsum _ (fun _ _ => bot_le)
    _ ≤ ∑' i, ENNReal.ofReal (fourthWeight i * C) := by
      rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
      apply ENNReal.tsum_le_tsum
      intro i
      have hj : Integrable (f i) μ := (hi i).1.const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall (hn i))]
      unfold f
      rw [integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hi i).2 (fourthWeight_nonneg i))
    _ < ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg (fourthWeight_nonneg i) hC)
        (fourthWeight_summable.mul_right C)]
      exact ENNReal.ofReal_lt_top

end WP.V5.Brownian.BC.StationaryLabelPair
