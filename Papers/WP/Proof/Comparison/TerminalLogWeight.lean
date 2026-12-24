import Papers.WP.Proof.Comparison.TerminalWeighted

/-! The logarithmic lower bound for the clipped weight at small genus. -/

noncomputable section
set_option autoImplicit false

namespace WP

/-- At genus zero or one at least half the markings are inactive.
The error constant in the logarithmic estimate depends only on the clipping parameter. -/
theorem terminal_log_weight_lower (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ (g : ℕ) (d : List ℕ), g ≤ 1 → 1 ≤ d.length →
      d.sum ≤ dimension g d.length →
        d.length ≤ 2 * inactive d ∧
        (d.length : ℝ) / 4 * Real.log d.length - K * d.length ≤
          Real.log (clippedWeight c d) := by
  refine ⟨1 + 1 / c ^ 2, by positivity, ?_⟩
  intro g d hg hn hd
  constructor
  · have hi := length_le_sum_add_twice_inactive d
    unfold dimension at hd
    omega
  have hn' : 1 ≤ (d.length : ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hl := Real.log_nonneg hn'
  let A := Real.log d.length / 4
  have hA : 0 ≤ A := div_nonneg hl (by norm_num)
  have he := exp_complexity_div_weight_small_genus c hc A hA g d hg hd
  have hu := Real.log_le_log (div_pos (Real.exp_pos _) (clippedWeight_pos c d)) he
  rw [Real.log_div (Real.exp_pos _).ne' (clippedWeight_pos c d).ne',
    Real.log_exp, Real.log_exp, div_pow, sq, ← Real.exp_add,
    show 2 * A + 2 * A = Real.log d.length by unfold A; ring, Real.exp_log hn₀] at hu
  have hh : (d.length : ℝ) ≤ complexity g d.length + (2 : ℝ) := by
    exact_mod_cast (show d.length ≤ complexity g d.length + 2 by unfold complexity; omega)
  have hm := mul_le_mul_of_nonneg_left hh hA
  rw [show (1 + 1 / c ^ 2) * (d.length : ℝ) = d.length + (d.length : ℝ) / c ^ 2 by ring]
  dsimp only [A] at hu hm
  linarith only [hm, hu, Real.log_le_sub_one_of_pos hn₀, hn']

end WP
