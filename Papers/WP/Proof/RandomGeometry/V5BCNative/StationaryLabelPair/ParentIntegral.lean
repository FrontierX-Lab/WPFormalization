import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryLabelPair.Erasure

/-! Exact parent-angle integration with the genuine reflected H derivative
in the already proved stationary density. No replacement stationary law or
new analytic input is used. Weak boundary notation is Lebesgue-equivalent
to the paper's strict triangle and is kept explicit below. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic WP.V5.Brownian.AnalyticClosure
open WP.V5.Brownian.BC.CoefficientRoot

def stationaryLabelDensity (a b : ℝ) : ℝ :=
  if 0≤a ∧ 0≤b ∧ a+b<Real.pi then
    (-2/Real.cos WP.firstJ₀Zero)*Fcrit b*H a*H (Real.pi-a-b) else 0

lemma measurable_stationaryLabelDensity :
    Measurable (fun ab : ℝ×ℝ => stationaryLabelDensity ab.1 ab.2) := by
  have hdom : MeasurableSet {ab : ℝ×ℝ | 0≤ab.1 ∧ 0≤ab.2 ∧ ab.1+ab.2<Real.pi} := by
    measurability
  unfold stationaryLabelDensity
  exact Measurable.ite hdom
    ((((measurable_Fcrit.comp measurable_snd).const_mul _).mul
      (measurable_H.comp measurable_fst)).mul
      (measurable_H.comp ((measurable_const.sub measurable_fst).sub measurable_snd)))
    measurable_const

lemma stationaryLabelDensity_nonneg (a b : ℝ) : 0 ≤ stationaryLabelDensity a b := by
  unfold stationaryLabelDensity
  split_ifs with h
  · have ha : a∈Icc (0 : ℝ) Real.pi := ⟨h.1,by linarith [h.2.1,h.2.2]⟩
    have hb : b∈Icc (0 : ℝ) Real.pi := ⟨h.2.1,by linarith [h.1,h.2.2]⟩
    have hc : Real.pi-a-b∈Icc (0 : ℝ) Real.pi := ⟨by linarith [h.2.2],by linarith [h.1,h.2.1]⟩
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg_of_nonpos (by norm_num) actual_cos_first_zero_neg.le)
      (criticalF_native_pos b hb).le) (actual_H_nonneg_closed a ha))
      (actual_H_nonneg_closed _ hc)
  · exact le_refl 0

lemma reflected_derivative_initial_integral (s : ℝ) :
    (∫ θ : ℝ in 0..s,deriv H (Real.pi-θ)) = -H (Real.pi-s) := by
  rw [intervalIntegral.integral_comp_sub_left]
  simp only [sub_zero]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (actual_H_hasDerivAt t).differentiableAt.hasDerivAt)
    (actual_H_deriv_continuous.intervalIntegrable _ _),actual_H_pi_zero]
  ring

lemma parent_density_cancel (θ a b : ℝ) (hθ : θ∈Ico 0 Real.pi)
    (hab : 0≤a ∧ 0≤b ∧ a+b<Real.pi) :
    stationaryTypeDensity θ*(2*orientedSplitDensity θ b a) =
      (Iio (a+b)).indicator
        (fun θ => (2*Fcrit b*H a/Real.cos WP.firstJ₀Zero)*deriv H (Real.pi-θ)) θ := by
  by_cases hcut : θ<a+b
  · rw [indicator_of_mem (show θ∈Iio (a+b) from hcut)]
    unfold stationaryTypeDensity orientedSplitDensity
    rw [ite_eq_left ⟨hab.2.1,hab.1,by linarith,by linarith [hab.2.2]⟩]
    field_simp [ne_of_gt (criticalH_native_pos θ hθ),ne_of_lt actual_cos_first_zero_neg]
  · rw [indicator_of_notMem (show θ∉Iio (a+b) from hcut)]
    unfold orientedSplitDensity
    have hn : ¬(0≤b ∧ 0≤a ∧ θ<b+a ∧ b+a<Real.pi) := by
      intro h;exact hcut (by linarith [h.2.2.1])
    rw [ite_eq_right hn,mul_zero,mul_zero]

/-- The exact printed joint label-angle density after integrating the actual
stationary parent. a is continuation theta_i; b is its finite sibling. -/
theorem actual_stationary_parent_integral (a b : ℝ) :
    (∫ θ : ℝ in Ico 0 Real.pi,
      stationaryTypeDensity θ*(2*orientedSplitDensity θ b a)) = stationaryLabelDensity a b := by
  by_cases hab : 0≤a ∧ 0≤b ∧ a+b<Real.pi
  · have he : (fun θ : ℝ => stationaryTypeDensity θ*(2*orientedSplitDensity θ b a)) =ᵐ[
        volume.restrict (Ico 0 Real.pi)]
        (Iio (a+b)).indicator
          (fun θ => (2*Fcrit b*H a/Real.cos WP.firstJ₀Zero)*deriv H (Real.pi-θ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ico] with θ hθ
      exact parent_density_cancel θ a b hθ hab
    rw [integral_congr_ae he,integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio (a+b)∩Ico (0 : ℝ) Real.pi=Ico 0 (a+b) := by
      ext θ
      constructor
      · intro h;exact ⟨h.2.1,h.1⟩
      · intro h;exact ⟨h.2,⟨h.1,lt_trans h.2 hab.2.2⟩⟩
    rw [hset,integral_const_mul,integral_Ico_eq_integral_Ioc,
      ←intervalIntegral.integral_of_le (by linarith [hab.1,hab.2.1] : 0≤a+b),
      reflected_derivative_initial_integral,stationaryLabelDensity,ite_eq_left hab]
    rw [show Real.pi-(a+b)=Real.pi-a-b by ring]
    ring
  · have hz : (fun θ : ℝ => stationaryTypeDensity θ*(2*orientedSplitDensity θ b a)) = fun _ => 0 := by
      funext θ
      have hn : ¬(0≤b ∧ 0≤a ∧ θ<b+a ∧ b+a<Real.pi) := by
        intro h;exact hab ⟨h.2.1,h.1,by linarith [h.2.2.2]⟩
      rw [orientedSplitDensity,ite_eq_right hn,mul_zero,mul_zero]
    rw [hz,integral_zero,stationaryLabelDensity,ite_eq_right hab]

end WP.V5.Brownian.BC.StationaryLabelPair
