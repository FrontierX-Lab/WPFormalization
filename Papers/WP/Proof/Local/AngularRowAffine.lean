import Papers.WP.Proof.Local.AngularRowIntegral
import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineSource.FullSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryAnalytic.ActualRegularizedPoissonNumerator

/-! Evaluate an affine test of the regularized corrector on the genuine angular kernel. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure


theorem valid_peakPair {θ : ℝ} {s : SpineStep} (hs : ValidStep θ s) :
    (peakPair s).1 ∈ Ico (0 : ℝ) Real.pi ∧ (peakPair s).2 ∈ Ico (0 : ℝ) Real.pi :=
  ⟨⟨(add_pos hs.1 hs.2.1).le,hs.2.2.2.1⟩,hs.2.1.le,
    (lt_add_of_pos_left _ hs.1).trans hs.2.2.2.1⟩

theorem peakPair_integrable (x : SpineType) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (C : ℝ) (hfC : ∀ t ∈ Ico (0 : ℝ) Real.pi, ∀ y ∈ Ico (0 : ℝ) Real.pi, |f (t, y)| ≤ C) :
    Integrable (fun s => f (peakPair s)) (spineStepMeasure x) := by
  have : IsProbabilityMeasure (spineStepMeasure x) := by
    rw [← actualStepKernel_apply]
    infer_instance
  apply Integrable.of_bound (hf.comp measurable_peakPair).aestronglyMeasurable C
  filter_upwards [SourceConstruction.spineStep_ae_valid x] with s hs
  obtain ⟨ht,hy⟩ := valid_peakPair hs
  exact (Real.norm_eq_abs _).trans_le (hfC _ ht _ hy)

theorem angular_affine_slice {e t : ℝ} (he : 0 < e) (ht : t ∈ Icc (0 : ℝ) Real.pi)
    (D a b : ℝ) :
    (∫ y in 0..t, 2 * (Fcrit (t-y) * H y / D) *
      (a + b * actualRegularizedPoissonRatio e y)) =
      (-(deriv H t) * a + b * (-deriv (actualRegularizedPoissonNumerator e) t -
        H t * actualRegularizedCotangent e t)) / D := by
  have hmul (y : ℝ) (hy : y ∈ uIcc 0 t) :
      H y * actualRegularizedPoissonRatio e y = actualRegularizedPoissonNumerator e y := by
    rw [uIcc_of_le ht.1] at hy
    rcases (hy.2.trans ht.2).eq_or_lt with hy' | hy'
    · rw [hy', actual_H_pi_zero, zero_mul, actualRegularizedPoissonNumerator_pi]
    exact mul_div_cancel₀ _ (criticalH_native_pos y ⟨hy.1,hy'⟩).ne'
  have h₁ : Continuous (fun y => (2*a) * (H y * Fcrit (t-y))) := by
    have hf := WP.V5.Brownian.AnalyticClosure.actual_Fcrit_continuous
    have hH := actual_H_continuous
    fun_prop
  have h₂ : Continuous (fun y =>
      (2*b) * (Fcrit (t-y) * actualRegularizedPoissonNumerator e y)) := by
    have hf := WP.V5.Brownian.AnalyticClosure.actual_Fcrit_continuous
    have hG := actualRegularizedPoissonNumerator_continuous he
    fun_prop
  calc
    _ = ∫ y in 0..t, ((2*a) * (H y * Fcrit (t-y)) +
        (2*b) * (Fcrit (t-y) * actualRegularizedPoissonNumerator e y)) / D := by
      apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      rw [← hmul y hy]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_div,intervalIntegral.integral_add
        (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
        actual_HF_convolution t ht.1, (actual_H_hasDerivAt t).deriv,
        (actualRegularizedPoissonNumerator_hasDerivAt he ht.1).deriv,
        actualRegularizedAngularReward]
      ring

theorem angular_affine_row (x : SpineType) {e : ℝ} (he : 0 < e)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    (∫ s, a (peakPair s).1 + b (peakPair s).1 * actualRegularizedPoissonRatio e (peakPair s).2
      ∂spineStepMeasure x) =
      (∫ t in (x : ℝ)..Real.pi, -(deriv H t) * a t + b t *
        (-deriv (actualRegularizedPoissonNumerator e) t - H t * actualRegularizedCotangent e t))
      / H x := by
  let f : ℝ × ℝ → ℝ := fun p => a p.1 + b p.1 * actualRegularizedPoissonRatio e p.2
  have hf : Measurable f := (ha.measurable.comp measurable_fst).add
    ((hb.measurable.comp measurable_fst).mul
      ((measurable_actualRegularizedPoissonRatio he).comp measurable_snd))
  have hi : Integrable (fun s => f (peakPair s)) (spineStepMeasure x) := by
    have hc : IsCompact (Icc (0 : ℝ) Real.pi) := isCompact_Icc
    obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hb.continuousOn
    obtain ⟨C,_,hC⟩ := actualRegularizedPoissonRatio_bounded he
    apply peakPair_integrable x hf (A+B*C)
    intro t ht y hy
    have ht' := Ico_subset_Icc_self ht
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (Real.norm_eq_abs _).symm.trans_le (hA t ht')
    · rw [abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hB t ht'))
        (hC y hy) (abs_nonneg _) ((norm_nonneg _).trans (hB t ht'))
  change (∫ s, f (peakPair s) ∂spineStepMeasure x) = _
  rw [actual_peakPair_integral x hf hi, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le x.property.2.le] at ht
  exact angular_affine_slice he ⟨x.property.1.trans ht.1,ht.2⟩ (H x) (a t) (b t)

end WP.V5.Brownian.BC.StationaryLabelPair
