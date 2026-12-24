import Papers.WP.Proof.RandomGeometry.V5Dense.DenseUniformShift

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.SignedParentShift
open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped Topology

/-- Adding a fixed number of cusps preserves the original dense regime. -/
theorem dense_add_nat (n : ℕ → ℕ) (hn : DenseGrowth n) (q : ℕ) :
    DenseGrowth (fun g => n g + q) := by
  apply tendsto_atTop_mono _ hn
  intro g
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right (n g) q)
    (Nat.cast_nonneg g)

/-- The actual epsilon vanishes at the computed parent saddle. -/
theorem dense_epsilon_tendsto_zero (n : ℕ → ℕ) (hn : DenseGrowth n) :
    Tendsto (fun g => denseEpsilon g (n g)) atTop (𝓝 0) := by
  have hx := (dense_saddle_tendsto_left n hn).mono_right nhdsWithin_le_nhds
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (hx.div_const xCritical)
  simpa only [denseEpsilon,div_self Analysis.xCritical_pos_parameter.ne', sub_self] using ht

/-- Every fixed backward shift is covered by the already proved actual
C/epsilon window. No model coefficient or prescribed limiting value is used. -/
theorem fixed_backward_shift (P : PsiTheory) (n : ℕ → ℕ)
    (hn : DenseGrowth n) (q : ℕ) :
    Tendsto (fun g => shiftedRatio P g (n g) q) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hε := (tendsto_const_nhds.mul (dense_epsilon_tendsto_zero n hn) :
    Tendsto (fun g => (q : ℝ) * denseEpsilon g (n g)) atTop (𝓝 ((q : ℝ) * 0)))
  simp only [mul_zero] at hε
  have hsmall := hε.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [dense_shifts_uniform P n hn 1 (η/2) (by positivity),
      dense_window_data n hn 1, hsmall] with g hshift hdata hq
  have hwindow : (q : ℝ) ≤ 1 / denseEpsilon g (n g) :=
    (le_div_iff₀ hdata.2.2.1).mpr hq.le
  have habs := hshift q hwindow
  rw [Real.dist_eq]
  linarith

end WP.V5.Stage1.SignedParentShift
