import Papers.WP.Proof.Analysis.V5AnalyticWeightedAverage

noncomputable section
namespace WP.Analysis.V5
open Set MeasureTheory

/-- The analytic second logarithm remainder, with its actual convergent kernel. -/
def sourceLogKernel (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0)..1, -(t:ℂ)/(1+(t:ℂ)*z)

lemma sourceLogKernel_analytic : AnalyticAt ℂ sourceLogKernel 0 := by
  let A : ℝ → ℂ →L[ℂ] ℂ := fun t => (t:ℂ) • ContinuousLinearMap.id ℂ ℂ
  let w : ℝ → ℂ := fun t => -(t:ℂ)
  have hA : Continuous A := Complex.continuous_ofReal.smul continuous_const
  have hAB (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖A t‖ ≤ 1 := by
    simp only [A,norm_smul,ContinuousLinearMap.norm_id,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg ht.1]
    exact ht.2
  have hw : Continuous w := Complex.continuous_ofReal.neg
  have hwB (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖w t‖ ≤ 1 := by
    simp only [w,norm_neg,Complex.norm_real,Real.norm_eq_abs]
    rw [abs_of_nonneg ht.1]
    exact ht.2
  have hf : AnalyticAt ℂ (fun z : ℂ => (1+z)⁻¹) 0 :=
    (analyticAt_const.add analyticAt_id).inv (by simp)
  convert analyticAt_interval_weighted_average_contractions _ hf A hA hAB w hw hwB using 1
  funext z
  simp [sourceLogKernel,A,w,div_eq_mul_inv]

lemma sourceLogKernel_zero : sourceLogKernel 0 = -(1/2:ℂ) := by
  simp only [sourceLogKernel,mul_zero,add_zero,div_one]
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_ofReal]
  norm_num

end WP.Analysis.V5
