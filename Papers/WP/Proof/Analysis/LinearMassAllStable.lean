import Papers.WP.Proof.Analysis.LinearMassStable

/-! The unmarked central coefficient completes the stable range of (4.21). -/

noncomputable section
set_option autoImplicit false

namespace WP
open Analysis

private lemma linear_mass_central :
    ∃ C : ℝ, 0 < C ∧ ∀ h m : ℕ, 2 ≤ h → 2 * m = 3 * h →
      ∀ Y ∈ Set.Icc 0 y₀, linearS₀ Y h m ≤ C * Real.sqrt h := by
  obtain ⟨T, ht⟩ := theta_uniform_bound
  let B := max T 1
  have hb : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨c, hc, H, hu⟩ := harmonicSumMass_central_lower 0 le_rfl
  obtain ⟨d, hd, hf⟩ := harmonicSumMass_finite_lower (H+1) (2*H) (by omega)
  refine ⟨max (B / c) (B / d), (div_pos hb hc).trans_le (le_max_left _ _), ?_⟩
  intro h m hh hm Y hY
  have hr : 1 ≤ Real.sqrt (h : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ h by omega))
  have hr' := zero_lt_one.trans_le hr
  have hprob := linearS0_probability_bound Y h m hh hY B hb.le
    (fun l => (ht Y hY l).trans (le_max_left _ _))
  by_cases he : H ≤ h
  · have hm' : 2 * (m : ℝ) = 3 * (h : ℝ) := by exact_mod_cast hm
    have hu' := hu h he (by omega) Y hY m (by
      rw [show (m : ℝ) - 3 * h / 2 = 0 by linarith, abs_zero, zero_mul])
    refine (hprob.trans (div_le_div_of_nonneg_left hb.le (div_pos hc hr') hu')).trans ?_
    rw [div_div_eq_mul_div, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hr'.le
  · have hf' := hf h (by omega) (by omega) m (by omega) Y hY
    refine (hprob.trans (div_le_div_of_nonneg_left hb.le hd hf')).trans ?_
    exact (le_mul_of_one_le_right (div_pos hb hd).le hr).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr'.le)

/-- Both uniform estimates for every stable type, allowing also the empty degree tuple. -/
theorem linear_mass_bounds_all_stable : ∃ C : ℝ, 0 < C ∧
    ∀ g : ℕ, ∀ d : List ℕ, Stable g d.length → d.sum ≤ dimension g d.length →
    ∀ Y ∈ Set.Icc 0 y₀,
      linearS₀ Y (complexity g d.length) (deficit g d) ≤ C * Real.sqrt (complexity g d.length) ∧
      (6 ≤ 2*d.sum+d.length →
        linearS₀ Y (complexity g d.length) (deficit g d) ≤
          C*(complexity g d.length)/(2*(d.sum : ℝ)+d.length)) := by
  obtain ⟨B,hB,hmarked⟩ := linear_mass_bounds_stable
  obtain ⟨C,_,hcenter⟩ := linear_mass_central
  refine ⟨max B C, hB.trans_le (le_max_left _ _), ?_⟩
  intro g d hs hd Y hY
  by_cases hn : 1 ≤ d.length
  · obtain ⟨h₁,h₂⟩ := hmarked g d hs hn hd Y hY
    refine ⟨h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
      fun hL => ?_⟩
    exact (h₂ hL).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) (by positivity))
  · have hnil := List.length_eq_zero_iff.mp (show d.length = 0 by omega)
    subst d
    have hh : 2 ≤ complexity g 0 := by
      simp only [List.length_nil, Stable, complexity] at *
      omega
    have hm : 2 * deficit g [] = 3 * complexity g 0 := by
      simp only [deficit, dimension, List.sum_nil, List.length_nil, Stable, complexity] at *
      omega
    refine ⟨(hcenter _ _ hh hm Y hY).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)), ?_⟩
    simp

end WP
