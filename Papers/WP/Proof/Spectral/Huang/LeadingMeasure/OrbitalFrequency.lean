import Papers.WP.Proof.Spectral.Huang.LeadingMeasure.CauchySignedIntegral
import Papers.WP.Proof.Spectral.Huang.RecordSource.RepetitionIntegralSharp
import Papers.WP.Proof.Spectral.Huang.Simple.SimpleCoefficientIntegrability
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Change variables in the actual signed orbital leading functional, with all repetitions. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace WP.V5.Spectral.LeadingMeasure
open Set MeasureTheory RetainedProof RecordsProof

private def inverseRepetition (j : ℕ) : ℝ := (((j+1 : ℕ):ℝ))⁻¹

private theorem inverse_repetition_pos (j : ℕ) : 0 < inverseRepetition j := by
  unfold inverseRepetition
  positivity

private theorem integrable_scaled_Ioi {F : ℝ → ℝ} (hF : IntegrableOn F (Ioi 0))
    {a : ℝ} (ha : 0 < a) : IntegrableOn (fun x => a * F (a*x)) (Ioi 0) := by
  have hI : Integrable ((Ioi (0:ℝ)).indicator F) :=
    (integrable_indicator_iff measurableSet_Ioi).2 hF
  have hc := (hI.comp_mul_left' ha.ne').const_mul a
  apply (integrable_indicator_iff measurableSet_Ioi).1
  apply hc.congr
  filter_upwards with x
  by_cases hx : 0 < x
  · rw [indicator_of_mem (show a*x ∈ Ioi (0:ℝ) from mul_pos ha hx),
      indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
  · have hax : a*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt hx)
    rw [indicator_of_notMem (show a*x ∉ Ioi (0:ℝ) from not_lt.mpr hax),
      indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx), mul_zero]

private theorem integral_scaled_Ioi (F : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi 0, a * F (a*x)) = ∫ x in Ioi 0, F x := by
  rw [integral_const_mul, ← smul_eq_mul, integral_comp_mul_left_Ioi' F 0 ha, mul_zero]

set_option maxHeartbeats 3000000 in
-- The exact change of variables cancels the repeated hyperbolic denominators.
private theorem orbital_term_after_scaling (f : ℝ → ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    inverseRepetition j * repetitionTerm f simpleLeadingKernel j (inverseRepetition j*x) =
      inverseRepetition j *
        (2 * Real.sinh (inverseRepetition j*x/2)^2 / Real.sinh (x/2)) * f x := by
  let r := inverseRepetition j
  have hr : 0 < r := inverse_repetition_pos j
  have hProd : (((j+1:ℕ):ℝ)) * (r*x) = x := by dsimp [r,inverseRepetition]; field_simp
  have hS : Real.sinh (x/2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
  unfold repetitionTerm simpleLeadingKernel
  change r * ((r*x)^2 * f ((((j+1:ℕ):ℝ))*(r*x)) /
      (2 * Real.sinh ((((j+1:ℕ):ℝ))*(r*x)/2)) *
        (if r*x = 0 then 1 else (2 * Real.sinh (r*x/2) / (r*x))^2)) = _
  rw [hProd, ite_eq_right (mul_pos hr hx).ne']
  change r * ((r*x)^2 * f x / (2 * Real.sinh (x/2)) *
      ((2 * Real.sinh (r*x/2) / (r*x))^2)) =
    r * (2 * Real.sinh (r*x/2)^2 / Real.sinh (x/2)) * f x
  field_simp [hr.ne',hx.ne',hS]

private theorem leading_kernel_global_measurable : Measurable simpleLeadingKernel := by
  unfold simpleLeadingKernel
  have hSinh := Real.continuous_sinh.measurable.comp (measurable_id.div_const 2)
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (((measurable_const.mul hSinh).div measurable_id).pow_const 2)

set_option maxHeartbeats 3000000 in
-- The majorant tracks the compact cutoff under either positive repetition scale.
private theorem scaled_orbital_point_abs
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    |inverseRepetition j * repetitionTerm f simpleLeadingKernel j (inverseRepetition j*x)| ≤
      (Real.exp T*B*x) / ((↑(j+1):ℝ)^3) := by
  let k : ℝ := ↑(j+1)
  let a := inverseRepetition j
  have hk : 0 < k := by dsimp [k]; positivity
  have ha : 0 < a := inverse_repetition_pos j
  have ha' : a = k⁻¹ := rfl
  have hW (y : ℝ) (hy : 0 < y) : |simpleLeadingKernel y| ≤ 1*(1+y)^0*Real.exp y := by
    simpa only [pow_zero,one_mul] using simple_leading_kernel_bound y hy.le
  by_cases hcut : x ≤ T
  · have hcut' : a*x ≤ T/k := by rw [ha',div_eq_inv_mul]; gcongr
    have h := repetition_term_sharp_pointwise f simpleLeadingKernel T B 1 0 hf (by norm_num)
      hW j (a*x) (mul_pos ha hx) hcut'
    simp only [pow_zero, mul_one, one_mul] at h
    rw [abs_mul, abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
    change a * ((Real.exp T*B/k)*(a*x)) = _
    rw [ha']
    field_simp [hk.ne']
    dsimp [k]
    ring
  · have hcut' : T/k < a*x := by rw [ha',div_eq_inv_mul]; gcongr; exact lt_of_not_ge hcut
    rw [repetition_term_zero_above f simpleLeadingKernel T B hf j (a*x) (mul_pos ha hx) hcut']
    have hB := hf.2.1
    simp only [mul_zero,abs_zero]
    positivity

set_option maxHeartbeats 3000000 in
-- The orbital identity combines the exact rescaling with a summable integral bound.
/-- Actual orbital functional after the exact positive repetition substitution.
The k=1 contribution is the trivial eigenvalue kernel plus its decaying compensation. -/
theorem huang_leading_orbital_frequency
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    huangLeadingOrbital f =
      ∫ x in Ioi 0, f x * (2*Real.cosh (x/2) +
        ((1/2 : ℝ) + cauchyCosinePairing x leadingCauchyDensity)) := by
  let μ := volume.restrict (Ioi (0:ℝ))
  let F := repetitionTerm f simpleLeadingKernel
  let G (j : ℕ) (x : ℝ) := inverseRepetition j * F j (inverseRepetition j*x)
  let K (j : ℕ) (x : ℝ) := inverseRepetition j *
    (2*Real.sinh (inverseRepetition j*x/2)^2/Real.sinh (x/2))
  let C := Real.exp T*B*T^2/2
  have hW (y : ℝ) (hy : 0 < y) : |simpleLeadingKernel y| ≤ 1*(1+y)^0*Real.exp y := by
    simpa only [pow_zero,one_mul] using simple_leading_kernel_bound y hy.le
  have hTerm (j : ℕ) := repetition_term_integral_norm f simpleLeadingKernel T B 1 0 hf
    (by norm_num) leading_kernel_global_measurable hW j
  have hiF (j : ℕ) : Integrable (F j) μ := (hTerm j).1
  have hiG (j : ℕ) : Integrable (G j) μ := integrable_scaled_Ioi (hiF j) (inverse_repetition_pos j)
  have hnF : Summable (fun j : ℕ => ∫ x, ‖F j x‖ ∂μ) := by
    have hMajor : Summable fun j : ℕ => C / (↑(j+1):ℝ)^3 := by
      simpa only [div_eq_mul_inv,one_mul] using zeta_three_summable.mul_left C
    refine hMajor.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_)
    simpa only [C,μ,F,Real.norm_eq_abs,pow_zero,one_mul,mul_one] using (hTerm j).2
  have hNormEq (j : ℕ) : (∫ x, ‖G j x‖ ∂μ) = ∫ x, ‖F j x‖ ∂μ := by
    unfold G
    simp only [norm_mul, Real.norm_eq_abs (inverseRepetition j),
      abs_of_pos (inverse_repetition_pos j)]
    exact integral_scaled_Ioi (fun x => ‖F j x‖) (inverse_repetition_pos j)
  have hnG : Summable (fun j : ℕ => ∫ x, ‖G j x‖ ∂μ) := by simpa only [hNormEq] using hnF
  have hScale (j : ℕ) : (∫ x, G j x ∂μ) = ∫ x, F j x ∂μ :=
    integral_scaled_Ioi (F j) (inverse_repetition_pos j)
  calc
    _ = ∫ x, ∑' j : ℕ, F j x ∂μ := actual_leading_repetition_eq f |>.symm
    _ = ∑' j : ℕ, ∫ x, F j x ∂μ := (integral_tsum_of_summable_integral_norm hiF hnF).symm
    _ = ∑' j : ℕ, ∫ x, G j x ∂μ := tsum_congr (fun j => (hScale j).symm)
    _ = ∫ x, ∑' j : ℕ, G j x ∂μ := integral_tsum_of_summable_integral_norm hiG hnG
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change 0 < x at hx
      have hEq (j : ℕ) : G j x = K j x * f x := orbital_term_after_scaling f j hx
      have hSummable : Summable (fun j => G j x) := by
        apply Summable.of_norm
        have hMajor : Summable fun j : ℕ => (Real.exp T*B*x) / (↑(j+1):ℝ)^3 := by
          simpa only [div_eq_mul_inv,one_mul] using zeta_three_summable.mul_left (Real.exp T*B*x)
        exact hMajor.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => by
          simpa only [G,F,Real.norm_eq_abs] using scaled_orbital_point_abs f T B hf j hx)
      have hFirst : K 0 x = 2*Real.cosh (x/2) - 2*Real.exp (-x/2) := by
        have hs : Real.sinh (x/2) ≠ 0 := (Real.sinh_pos_iff.mpr (by positivity)).ne'
        have hE : 2*Real.sinh (x/2) = 2*Real.cosh (x/2)-2*Real.exp (-x/2) := by
          rw [Real.sinh_eq,Real.cosh_eq,show -(x/2) = -x/2 by ring]
          ring
        have h0 : inverseRepetition 0 = 1 := by norm_num [inverseRepetition]
        simp only [K,h0,one_mul]
        calc
          2*Real.sinh (x/2)^2/Real.sinh (x/2) = 2*Real.sinh (x/2) := by field_simp
          _ = _ := hE
      have hSecond : K 1 x = (1/2 : ℝ) * (2*Real.sinh ((1/2)*x/2)^2/Real.sinh (x/2)) := by
        have h1 : inverseRepetition 1 = (1/2:ℝ) := by norm_num [inverseRepetition]
        simp only [K,h1]
      have hTail (j : ℕ) : K (j+1+1) x = (1/((j:ℝ)+3)) *
          (2*Real.sinh ((1/((j:ℝ)+3))*x/2)^2/Real.sinh (x/2)) := by
        have hI : inverseRepetition (j+1+1) = 1/((j:ℝ)+3) := by
          unfold inverseRepetition
          push_cast
          ring
        simp only [K,hI]
      change (∑' j : ℕ, G j x) = f x *
        (2*Real.cosh (x/2) + ((1/2:ℝ) + cauchyCosinePairing x leadingCauchyDensity))
      rw [hSummable.tsum_eq_zero_add,
        ((summable_nat_add_iff (f := fun j => G j x) 1).2 hSummable).tsum_eq_zero_add]
      simp only [hEq,zero_add,hFirst,hSecond,hTail,tsum_mul_right]
      rw [leading_cauchy_cosine_readout x hx]
      ring

end WP.V5.Spectral.LeadingMeasure
