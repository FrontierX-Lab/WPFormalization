import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.OrderedPrefixKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.ActualStationarity

/-! Actual whole-step sibling/continuation marginal. Integrating the SAME
critical finite side tree gives mass1; Bool counting gives2, never1/2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.AnalyticClosure

def labelPair (s : SpineStep) : ℝ × ℝ := (continuationType s,finiteType s)

lemma measurable_labelPair : Measurable labelPair :=
  measurable_snd.fst.snd.prodMk measurable_snd.fst.fst

lemma attached_pair_lintegral (θ : ℝ) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q, f q.1 ∂((splitAngleMeasure θ).bind (fun ab =>
      (criticalTreeMeasure ab.1).map (fun t => (ab,t))))) =
      ∫⁻ ab, f ab ∂splitAngleMeasure θ := by
  rw [Measure.lintegral_bind (f:=fun q : (ℝ×ℝ)×FiniteTree => f q.1)
    measurable_attachSideTree.aemeasurable (hf.comp measurable_fst).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [split_angles_ae_valid θ] with ab hab
  rw [lintegral_map (f:=fun q : (ℝ×ℝ)×FiniteTree => f q.1)
    (g:=fun t : FiniteTree => (ab,t)) (hf.comp measurable_fst)
    (measurable_const.prodMk measurable_id)]
  let := (finite_and_critical_probability ab.1 hab.1 1 (by omega)).2.2
  simp only [lintegral_const,measure_univ,mul_one]

lemma actual_step_pair_lintegral (θ : ℝ) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ s, f (labelPair s) ∂spineStepMeasure θ) =
      2*(∫⁻ ab, f ab.swap ∂splitAngleMeasure θ) := by
  rw [spineStepMeasure,Measure.prod_def,
    Measure.lintegral_bind (f:=fun s : SpineStep => f (labelPair s))
      (measurable_of_countable _).aemeasurable (hf.comp measurable_labelPair).aemeasurable]
  have he (o : Bool) : (∫⁻ s, f (labelPair s)
      ∂(((splitAngleMeasure θ).bind (fun ab =>
        (criticalTreeMeasure ab.1).map (fun t => (ab,t))))).map (Prod.mk o)) =
      ∫⁻ ab, f ab.swap ∂splitAngleMeasure θ := by
    rw [lintegral_map (f:=fun s : SpineStep => f (labelPair s))
      (g:=Prod.mk o) (hf.comp measurable_labelPair) measurable_prodMk_left]
    exact attached_pair_lintegral θ (fun ab => f ab.swap) (hf.comp measurable_swap)
  simp_rw [he]
  rw [lintegral_const]
  have hc : (Measure.count : Measure Bool) univ=2 := by
    simpa only [Finset.coe_univ,Finset.card_univ,Fintype.card_bool,Nat.cast_ofNat] using
      (Measure.count_apply_finset (Finset.univ : Finset Bool))
  rw [hc,mul_comm]

/-- Same literal full step, including its entire finite side tree. -/
theorem actual_step_labelPair_map (θ : ℝ) :
    (spineStepMeasure θ).map labelPair =
      (2 : ℝ≥0∞) • ((splitAngleMeasure θ).map Prod.swap) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map (g:=labelPair) hf measurable_labelPair,
    actual_step_pair_lintegral θ f hf,lintegral_smul_measure,
    lintegral_map (g:=Prod.swap) hf measurable_swap]
  rw [smul_eq_mul]

end WP.V5.Brownian.BC.StationaryLabelPair
