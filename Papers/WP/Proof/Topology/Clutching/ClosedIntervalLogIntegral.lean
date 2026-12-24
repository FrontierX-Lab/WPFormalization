import Papers.WP.Proof.Topology.Clutching.WindingLogIntegral

/-! The actual derivative integral formula needs C1 regularity only on [0,1].
Endpoint derivative values are removed by genuine measure-zero endpoint facts. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Analysis.WindingLogIntegral
open Set Topology WP.CircleLift MeasureTheory
open scoped unitInterval ContDiff

/-- Actual derivative quotient is integrable; endpoint differentiability is unnecessary. -/
theorem intervalIntegrable_deriv_div_on (h : ℝ → ℂ)
    (hc : ContDiffOn ℝ 1 h (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0) :
    IntervalIntegrable (fun t => deriv h t / h t) volume 0 1 := by
  have hdc := hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hi : IntervalIntegrable (fun t => derivWithin h (Icc 0 1) t / h t) volume 0 1 :=
    (hdc.div hc.continuousOn hn).intervalIntegrable_of_Icc zero_le_one
  apply hi.congr_uIoo
  rw [uIoo_of_le zero_le_one]
  intro t ht
  change derivWithin h (Icc 0 1) t / h t = deriv h t / h t
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

theorem integral_deriv_div_eq_winding_on (h : ℝ → ℂ) (hc : ContDiffOn ℝ 1 h (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0) (he : h 1 = h 0) :
    (∫ t in (0 : ℝ)..1, deriv h t / h t) =
      (winding (normalizedComplexPath h hc.continuousOn hn he) : ℂ) *
        (2 * Real.pi * Complex.I) := by
  have hdc : ContinuousOn (derivWithin h (Icc 0 1)) (Icc 0 1) :=
    hc.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (derivWithin h (Icc 0 1) t) t := by
    intro t ht
    exact ((hc.differentiableOn (by norm_num)) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  have hi := integral_logDerivative_eq_winding hc.continuousOn hdc hn hd he
  have heq : (∫ t in (0 : ℝ)..1, derivWithin h (Icc 0 1) t / h t) =
      ∫ t in (0 : ℝ)..1, deriv h t / h t := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    change derivWithin h (Icc 0 1) t / h t = deriv h t / h t
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact heq.symm.trans hi

theorem normalized_integral_deriv_div_on (h : ℝ → ℂ)
    (hc : ContDiffOn ℝ 1 h (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ≠ 0) (he : h 1 = h 0) :
    (1 / (2 * Real.pi * Complex.I)) * (∫ t in (0 : ℝ)..1, deriv h t / h t) =
      (winding (normalizedComplexPath h hc.continuousOn hn he) : ℂ) := by
  rw [integral_deriv_div_eq_winding_on h hc hn he]
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp

end WP.Analysis.WindingLogIntegral
