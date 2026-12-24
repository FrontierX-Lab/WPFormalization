import Papers.WP.Proof.External.Classical.ActualTwoTermRestrictionBounds

/-! Comparison of the quadratic terms in the two section bounds. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations.NativeCuts

private theorem no_positive_quadratic {r s t : ℝ}
    (h : ∀ m : ℕ, r * (m : ℝ) ^ 2 ≤ s * m + t) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 ((s + |t|) / r))
  have hm₁ := (le_max_left _ _).trans_lt hm
  have hm₂ := (div_lt_iff₀ hr).mp ((le_max_right _ _).trans_lt hm)
  have hl := mul_lt_mul_of_pos_right hm₂ (zero_lt_one.trans hm₁)
  have ht := mul_le_mul_of_nonneg_left hm₁.le (abs_nonneg t)
  linarith only [hl, ht, le_abs_self t, h m]

/-- The shift by one on the negative axis contributes lower order terms.
The first self-intersection is the only factor cancelled. -/
theorem index_of_section_growth {a b c u v : ℝ} (ha : 0 < a)
    (h : ∀ m : ℕ, 2 * u + 2 * (a * m) * v + c * (a * m) * (a * m + 1) ≤
      a * (b * m + 1) * (b * m + 1 + 1)) : a * c ≤ b ^ 2 := by
  have ht : a * (a * c - b ^ 2) ≤ 0 := by
    apply no_positive_quadratic (s := 3 * a * b - 2 * a * v - c * a) (t := 2 * a - 2 * u)
    intro m
    linarith only [h m]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right ht ha)

end WP.NefFoundations.NativeCuts
