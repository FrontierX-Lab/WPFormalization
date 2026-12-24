import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# Elementary quantitative estimates for shifted Gamma asymptotics

The logarithmic Taylor bounds are direct specializations of Mathlib's proved
remainder estimate. They do not use any Gamma asymptotic input.
-/

noncomputable section
namespace WP.Analysis
open Real Filter
open scoped Topology

/-- A uniform cubic remainder for the quadratic logarithm expansion. -/
theorem abs_log_one_add_sub_quadratic_le (u : ℝ) (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u + u ^ 2 / 2| ≤ 2 * |u| ^ 3 := by
  have hsmall : |-u| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hsmall 2
  have hden : 0 < 1 - |u| := by linarith
  have hbound : |u| ^ 3 / (1 - |u|) ≤ 2 * |u| ^ 3 := by
    apply (div_le_iff₀ hden).2
    nlinarith [pow_nonneg (abs_nonneg u) 3]
  have hpoly : (∑ i ∈ Finset.range 2, (-u) ^ (i + 1) / ((i : ℝ) + 1)) +
      Real.log (1 - -u) = Real.log (1 + u) - u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
    ring
  rw [hpoly, abs_neg] at h
  exact h.trans hbound

/-- Fixed shifts give a uniform cubic logarithmic remainder once the argument
is at least twice the shift's absolute size. -/
theorem abs_log_one_add_div_sub_quadratic_le (x c : ℝ) (hx : 0 < x)
    (hc : 2 * |c| ≤ x) :
    |Real.log (1 + c / x) - c / x + c ^ 2 / (2 * x ^ 2)| ≤
      2 * |c| ^ 3 / x ^ 3 := by
  have hsmall : |c / x| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hx]
    apply (div_le_iff₀ hx).2
    linarith
  have h := abs_log_one_add_sub_quadratic_le (c / x) hsmall
  have hpoly : (c / x) ^ 2 / 2 = c ^ 2 / (2 * x ^ 2) := by ring
  rw [hpoly, abs_div, abs_of_pos hx, div_pow] at h
  simpa only [mul_div_assoc] using h

end WP.Analysis
