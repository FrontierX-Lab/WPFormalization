import Papers.WP.Proof.Analysis.V5Foundations.ActualCharacteristicSlit
/-! Exact printed characteristic identity from the actual branch derivative
and FTC on the full off-segment domain. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsCharacteristicProof
open MeasureTheory Filter Set WP.Analysis
open scoped Topology
lemma complex_characteristic_off_segment (Y : ℝ) (hY : 0 ≤ Y) (t : ℂ)
    (ht : ¬(t.im=0 ∧ t.re ∈ Icc (-2*Real.sqrt Y) (2*Real.sqrt Y))) :
    t*characteristicRoot t Y*K Y ((t^2-4*Y)/2) = Complex.sin t-
      2*(∫ u : ℝ in (0)..Y, deriv X u/(t*characteristicRoot t u)) := by
  have ht0 := characteristic_t_ne_zero Y hY t ht
  have hs (u : ℝ) (hu : u ∈ Icc 0 Y) := characteristic_slit_off_segment Y hY t ht u hu
  have hqCont : ContinuousOn (fun u : ℝ => characteristicRoot t u) (Icc 0 Y) := by
    change ContinuousOn (fun u : ℝ => Complex.sqrt (1-4*(u:ℂ)/t^2)) _
    exact Complex.continuousOn_sqrt.comp (by fun_prop) hs
  have hD : Continuous (fun u : ℝ => deriv X u) := by
    have hg : Continuous (deriv X) := by
      simpa only [iteratedDeriv_one] using (iteratedDeriv_X_differentiable 1).continuous
    exact hg.comp Complex.continuous_ofReal
  have hInt : IntervalIntegrable
      (fun u : ℝ => -2*deriv X u/(t*characteristicRoot t u)) volume 0 Y := by
    apply ContinuousOn.intervalIntegrable_of_Icc hY
    exact ((continuous_const.mul hD).continuousOn).div (hqCont.const_mul t)
      (fun u hu => mul_ne_zero ht0 (characteristicRoot_ne_zero t u (hs u hu)))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=Y)
    (fun u hu => (weightedComplexCharacteristic_hasDerivAt t u ht0
      (hs u (by simpa only [uIcc_of_le hY] using hu))).comp_ofReal) hInt
  have hzero : weightedComplexCharacteristic t 0 = Complex.sin t := by
    change t*Complex.sqrt (1-4*0/t^2)*complexCharacteristicK t 0 = _
    simp only [mul_zero,zero_div,sub_zero,Complex.sqrt_one,mul_one]
    rw [complexCharacteristicK_eq]
    simp only [mul_zero,sub_zero]
    simpa only [rootKernel,K] using rootKernel_sine t
  simp only [Complex.ofReal_zero] at hFTC
  rw [hzero] at hFTC
  have hFTC' : (-2:ℂ)*(∫ u : ℝ in (0)..Y, deriv X u/(t*characteristicRoot t u)) =
      weightedComplexCharacteristic t Y-Complex.sin t := by
    rw [← intervalIntegral.integral_const_mul]
    simpa only [mul_div_assoc] using hFTC
  have hh : weightedComplexCharacteristic t Y = Complex.sin t-
      2*(∫ u : ℝ in (0)..Y, deriv X u/(t*characteristicRoot t u)) := by
    linear_combination -hFTC'
  simpa only [weightedComplexCharacteristic,complexCharacteristicK_eq] using hh

theorem characteristic_identity_off_segment_proved (Y : ℝ) (hY : Y ∈ Ico 0 y₀) (t : ℂ)
    (ht : ¬ (t.im = 0 ∧ t.re ∈ Icc (-2*Real.sqrt Y) (2*Real.sqrt Y))) :
    t*WP.Analysis.characteristicRoot t Y*K Y ((t^2-4*Y)/2) = Complex.sin t -
      2*(∫ u : ℝ in (0)..Y, deriv X u/(t*WP.Analysis.characteristicRoot t u)) := by
  exact complex_characteristic_off_segment Y hY.1 t ht

end WP.V5.FoundationsCharacteristicProof
