import Papers.WP.Proof.Analysis.BesselSignBounds
import Papers.WP.Proof.Analysis.BesselODE

/-! The quotient in the proof of the real-zero lemma is evaluated at zero
by its entire extension. The sign estimates use the original factorial series. -/

noncomputable section
namespace WP

open Set

/-- The complex quotient has a removable singularity with value one.
The polynomial bound includes the endpoint of the real interval. -/
theorem bessel_quotient_at_origin :
    ∃ F : ℂ → ℂ, (∀ z, AnalyticAt ℂ F z) ∧ F 0 = 1 ∧
      (∀ z : ℂ, z ≠ 0 → F z = X z / z) ∧
      ∀ y : ℝ, y ∈ Icc 0 (5 / 2 : ℝ) →
        (F y).im = 0 ∧ 0 < 1 - y / 2 + y ^ 2 / 12 - y ^ 3 / 144 ∧
        1 - y / 2 + y ^ 2 / 12 - y ^ 3 / 144 ≤ (F y).re := by
  refine ⟨fun z => -iteratedDeriv 2 X z, fun z =>
    ((iteratedDeriv_X_differentiable 2).analyticAt z).neg, ?_, ?_, ?_⟩
  · norm_num [iteratedDeriv_X_zero 2 (by decide)]
  · intro z hz
    apply (eq_div_iff hz).mpr
    linear_combination -Analysis.X_complex_ode z
  · intro y hy
    exact ⟨by simp [iteratedDeriv_X_im_ofReal], bessel_cubic_pos y hy, second_X_cubic_bound y hy⟩

/-- The decreasing cubic in the alternating-series estimate. -/
theorem bessel_cubic_strictAnti :
    StrictAntiOn (fun y : ℝ => 1 - y / 2 + y ^ 2 / 12 - y ^ 3 / 144) (Icc 0 (5 / 2)) := by
  intro x hx y hy hxy
  have h : 0 < 1 / 2 - (x + y) / 12 + (x ^ 2 + x * y + y ^ 2) / 144 := by
    nlinarith [hx.2, hy.2, sq_nonneg x, sq_nonneg y, mul_nonneg hx.1 hy.1]
  nlinarith only [mul_pos (sub_pos.mpr hxy) h]

/-- The two-term estimate includes the endpoints and the derivative is real. -/
theorem bessel_third_lower_bound (y : ℝ) (hy : y ∈ Icc 0 (5 / 2 : ℝ)) :
    (iteratedDeriv 3 X y).im = 0 ∧
      0 < 1 / 2 - y / 6 ∧ 1 / 2 - y / 6 ≤ (iteratedDeriv 3 X y).re := by
  refine ⟨iteratedDeriv_X_im_ofReal 3 y, by linarith [hy.2], ?_⟩
  have ha := besselMagnitude_antitone 2 0 y hy.1 (by norm_num; linarith [hy.2])
  have hs : HasSum (fun n : ℕ => (-1 : ℝ) ^ n * besselMagnitude 2 0 y n)
      (iteratedDeriv 3 X y).re := by
    simpa only [besselMagnitude, Nat.add_zero, mul_div_assoc] using third_X_hasSum y
  have hb := Antitone.alternating_series_le_tendsto hs.tendsto_sum_nat ha 1
  norm_num [besselMagnitude, Finset.sum_range_succ] at hb
  linarith

end WP
