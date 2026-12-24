import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelPair.ParentIntegral

/-! The parent-angle calculation is an actual nonnegative density integral,
with proved integrability and positivity, rather than a Bochner fallback. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic WP.V5.Brownian.AnalyticClosure
open WP.V5.Brownian.BC.CoefficientRoot

lemma oriented_density_nonneg (θ a b : ℝ) (hθ : θ∈Ico 0 Real.pi) :
    0 ≤ orientedSplitDensity θ b a := by
  unfold orientedSplitDensity
  split_ifs with h
  · have hb : b∈Icc (0 : ℝ) Real.pi := ⟨h.1,by linarith [h.2.1,h.2.2.2]⟩
    have ha : a∈Icc (0 : ℝ) Real.pi := ⟨h.2.1,by linarith [h.1,h.2.2.2]⟩
    exact div_nonneg (mul_nonneg (criticalF_native_pos b hb).le
      (actual_H_nonneg_closed a ha)) (criticalH_native_pos θ hθ).le
  · exact le_refl 0

lemma parent_density_integrable (a b : ℝ) :
    Integrable (fun θ : ℝ => stationaryTypeDensity θ*(2*orientedSplitDensity θ b a))
      (volume.restrict (Ico 0 Real.pi)) := by
  by_cases hab : 0≤a ∧ 0≤b ∧ a+b<Real.pi
  · have hc : Continuous (fun θ : ℝ =>
        (2*Fcrit b*H a/Real.cos WP.firstJ₀Zero)*deriv H (Real.pi-θ)) :=
      (actual_H_deriv_continuous.comp (continuous_const.sub continuous_id)).const_mul _
    have hi0 : Integrable (fun θ : ℝ =>
        (2*Fcrit b*H a/Real.cos WP.firstJ₀Zero)*deriv H (Real.pi-θ))
        (volume.restrict (Ico 0 Real.pi)) :=
      hc.continuousOn.integrableOn_Icc.mono_set Ico_subset_Icc_self
    have hi := hi0.indicator (s:=Iio (a+b)) measurableSet_Iio
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
    exact (parent_density_cancel θ a b hθ hab).symm
  · have he : (fun θ : ℝ => stationaryTypeDensity θ*(2*orientedSplitDensity θ b a)) = fun _ => 0 := by
      funext θ
      have hn : ¬(0≤b ∧ 0≤a ∧ θ<b+a ∧ b+a<Real.pi) := by
        intro h;exact hab ⟨h.2.1,h.1,by linarith [h.2.2.2]⟩
      rw [orientedSplitDensity,ite_eq_right hn,mul_zero,mul_zero]
    rw [he]
    exact integrable_zero _ _ _

lemma actual_stationary_parent_lintegral (a b : ℝ) :
    (∫⁻ θ : ℝ in Ico 0 Real.pi,
      ENNReal.ofReal (stationaryTypeDensity θ)*ENNReal.ofReal (2*orientedSplitDensity θ b a)) =
      ENNReal.ofReal (stationaryLabelDensity a b) := by
  have he : (fun θ : ℝ => ENNReal.ofReal (stationaryTypeDensity θ)*
      ENNReal.ofReal (2*orientedSplitDensity θ b a)) =ᵐ[volume.restrict (Ico 0 Real.pi)]
      (fun θ => ENNReal.ofReal (stationaryTypeDensity θ*(2*orientedSplitDensity θ b a))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
    exact (ENNReal.ofReal_mul (actual_stationary_density_nonneg θ ⟨hθ.1,hθ.2.le⟩)).symm
  rw [lintegral_congr_ae he,←ofReal_integral_eq_lintegral_ofReal (parent_density_integrable a b) ?_,
    actual_stationary_parent_integral]
  filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
  exact mul_nonneg (actual_stationary_density_nonneg θ ⟨hθ.1,hθ.2.le⟩)
    (mul_nonneg (by norm_num) (oriented_density_nonneg θ a b hθ))

lemma measurable_oriented_pair_density : Measurable
    (fun q : ℝ×(ℝ×ℝ) => ENNReal.ofReal (2*orientedSplitDensity q.1 q.2.2 q.2.1)) := by
  have hs : Measurable (fun q : ℝ×(ℝ×ℝ) => q.2.2+q.2.1) :=
    measurable_snd.snd.add measurable_snd.fst
  have hd : MeasurableSet {q : ℝ×(ℝ×ℝ) | 0≤q.2.2 ∧ 0≤q.2.1 ∧
      q.1<q.2.2+q.2.1 ∧ q.2.2+q.2.1<Real.pi} := by
    measurability
  have hm : Measurable (fun q : ℝ×(ℝ×ℝ) => orientedSplitDensity q.1 q.2.2 q.2.1) := by
    unfold orientedSplitDensity
    exact Measurable.ite hd
      (((measurable_Fcrit.comp measurable_snd.snd).mul
        (measurable_H.comp measurable_snd.fst)).div (measurable_H.comp measurable_fst))
      measurable_const
  exact (hm.const_mul 2).ennreal_ofReal

end WP.V5.Brownian.BC.StationaryLabelPair
