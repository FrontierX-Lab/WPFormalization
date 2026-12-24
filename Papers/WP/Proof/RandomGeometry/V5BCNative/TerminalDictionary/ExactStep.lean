import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.KernelMeasurability
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineKernel.ActualProbabilityKernel
import Mathlib.MeasureTheory.Measure.Prod

/-! Exact removal of the actual finite side tree, on the existing count/bind
definitions. The argument follows the frozen StepMarginal/StepSupport proofs,
without importing their unrelated growing-prefix geometry closure. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.TerminalDictionary
open MeasureTheory Set
open scoped ENNReal
open WP.V5.Brownian.BC BC.Common BC.Common.Followup SpineKernel
open StationaryAnalytic AnalyticClosure BC.CoefficientRoot

lemma split_density_measurable (θ:ℝ) :
    Measurable (fun ab:ℝ×ℝ=>ENNReal.ofReal (orientedSplitDensity θ ab.1 ab.2)) := by
  have hd : MeasurableSet {ab:ℝ×ℝ | 0≤ab.1 ∧ 0≤ab.2 ∧ θ<ab.1+ab.2 ∧ ab.1+ab.2<Real.pi} := by
    measurability
  exact (Measurable.ite hd
    ((measurable_Fcrit.comp measurable_fst).mul
      (measurable_H.comp measurable_snd) |>.div_const _) measurable_const).ennreal_ofReal

lemma split_angles_ae_valid (θ:ℝ) :
    ∀ᵐ ab ∂splitAngleMeasure θ, ab.1∈Ico 0 Real.pi ∧ ab.2∈Ico 0 Real.pi := by
  rw [splitAngleMeasure, ae_withDensity_iff (split_density_measurable θ)]
  apply ae_of_all
  intro ab hn
  have hd : 0≤ab.1 ∧ 0≤ab.2 ∧ θ<ab.1+ab.2 ∧ ab.1+ab.2<Real.pi := by
    by_contra h
    exact hn (by simp only [orientedSplitDensity,ite_eq_right h,ENNReal.ofReal_zero])
  exact ⟨⟨hd.1,by linarith [hd.2.1,hd.2.2.2]⟩,
    ⟨hd.2.1,by linarith [hd.1,hd.2.2.2]⟩⟩

lemma attached_continuation_lintegral (θ:ℝ) (f:ℝ→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ q, f q.1.2 ∂((splitAngleMeasure θ).bind (fun ab =>
      (criticalTreeMeasure ab.1).map (fun t => (ab,t))))) =
      ∫⁻ ab, f ab.2 ∂splitAngleMeasure θ := by
  rw [Measure.lintegral_bind (f:=fun q:(ℝ×ℝ)×FiniteTree=>f q.1.2) measurable_attachSideTree.aemeasurable
    (hf.comp measurable_fst.snd).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [split_angles_ae_valid θ] with ab hab
  rw [lintegral_map (f:=fun q:(ℝ×ℝ)×FiniteTree=>f q.1.2)
    (g:=fun t:FiniteTree=>(ab,t)) (hf.comp measurable_fst.snd)
    (measurable_const.prodMk measurable_id)]
  let := (finite_and_critical_probability ab.1 hab.1 1 (by omega)).2.2
  simp only [lintegral_const,measure_univ,mul_one]

lemma step_continuation_lintegral (θ:ℝ) (f:ℝ→ℝ≥0∞) (hf:Measurable f) :
    (∫⁻ s, f (continuationType s) ∂spineStepMeasure θ) =
      2 * ∫⁻ ab, f ab.2 ∂splitAngleMeasure θ := by
  rw [spineStepMeasure,Measure.prod_def,
    Measure.lintegral_bind (f:=fun s:SpineStep=>f (continuationType s)) (measurable_of_countable _).aemeasurable
      (hf.comp measurable_snd.fst.snd).aemeasurable]
  have he (o:Bool) : (∫⁻ s, f (continuationType s)
      ∂(((splitAngleMeasure θ).bind (fun ab =>
        (criticalTreeMeasure ab.1).map (fun t => (ab,t))))).map (Prod.mk o)) =
      ∫⁻ ab, f ab.2 ∂splitAngleMeasure θ := by
    rw [lintegral_map (f:=fun s:SpineStep=>f (continuationType s))
      (g:=Prod.mk o) (hf.comp measurable_snd.fst.snd) measurable_prodMk_left]
    exact attached_continuation_lintegral θ f hf
  simp_rw [he]
  rw [lintegral_const]
  have hc : (Measure.count : Measure Bool) univ=2 := by
    simpa only [Finset.coe_univ,Finset.card_univ,Fintype.card_bool,Nat.cast_ofNat] using
      (Measure.count_apply_finset (Finset.univ : Finset Bool))
  rw [hc,mul_comm]

end WP.V5.Brownian.TerminalDictionary
