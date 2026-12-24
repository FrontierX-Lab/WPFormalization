import Papers.WP.Proof.Geometry.PeriodicCutoffs.Derivative

/-! The derivative of the scaled positive nodal truncation is confined to its transition strip. -/

noncomputable section

open Set
open scoped ContDiff

namespace WP.V5.Spectral.Classical

open WP.V5.Stage1.PeriodicPartition

attribute [local instance] Classical.propDecidable

/-- The derivative of the nodal cutoff, multiplied by the section value,
has a uniform bound and vanishes outside the shrinking transition strip. -/
theorem positive_nodal_truncation_weighted_derivative :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε t : ℝ), 0 < ε →
      |t * deriv (fun s => Real.smoothTransition ((s - ε) / ε)) t| ≤
        if t ∈ Ioo ε (2 * ε) then C else 0 := by
  have hdiff : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hC := hdiff.continuous_deriv (by norm_num)
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) hC.continuousOn
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨2 * B, mul_nonneg (by norm_num) hB, ?_⟩
  intro ε t hε
  let L (s : ℝ) := (s - ε) / ε
  have hL : DifferentiableAt ℝ L t :=
    (differentiableAt_id.sub (differentiableAt_const ε)).div_const _
  have hDeriv : deriv (fun s => Real.smoothTransition ((s - ε) / ε)) t =
      deriv Real.smoothTransition (L t) * ε⁻¹ := by
    change deriv (Real.smoothTransition ∘ L) t = _
    have hS : DifferentiableAt ℝ Real.smoothTransition (L t) :=
      (hdiff.differentiable (by norm_num)).differentiableAt
    rw [deriv_comp t hS hL]
    have hLD : deriv L t = ε⁻¹ := by
      simp [L, deriv_div_const, deriv_sub_const, one_div]
    rw [hLD]
  rw [hDeriv]
  by_cases hL₀ : L t ≤ 0
  · rw [smoothTransition_deriv_zero_left _ hL₀, zero_mul, mul_zero, abs_zero]
    split_ifs <;> positivity
  by_cases hL₁ : 1 ≤ L t
  · rw [smoothTransition_deriv_zero_right _ hL₁, zero_mul, mul_zero, abs_zero]
    split_ifs <;> positivity
  have ht : t ∈ Ioo ε (2 * ε) := by
    have hLeft : 0 < (t - ε) / ε := lt_of_not_ge hL₀
    have hRight : (t - ε) / ε < 1 := lt_of_not_ge hL₁
    exact ⟨by linarith only [(div_pos_iff_of_pos_right hε).mp hLeft],
      by linarith only [(div_lt_iff₀ hε).mp hRight]⟩
  have hBound : |deriv Real.smoothTransition (L t)| ≤ B := by
    simpa only [Real.norm_eq_abs] using
      (hb (L t) ⟨(lt_of_not_ge hL₀).le, (lt_of_not_ge hL₁).le⟩).trans (le_max_left b 0)
  have hScale : |t * ε⁻¹| ≤ 2 := by
    rw [← div_eq_mul_inv, abs_of_nonneg (div_nonneg (hε.trans ht.1).le hε.le)]
    exact (div_le_iff₀ hε).mpr ht.2.le
  have hRearrange : t * (deriv Real.smoothTransition (L t) * ε⁻¹) =
      (t * ε⁻¹) * deriv Real.smoothTransition (L t) := by ring
  rw [ite_eq_left ht, hRearrange, abs_mul]
  exact mul_le_mul hScale hBound (abs_nonneg _) (by norm_num)

end WP.V5.Spectral.Classical
