import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingDVV

/-! Uniform exponential majorant and limit of the hyperbolic logarithmic gap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

def soft (r z : ℝ) := log (1 + exp (r / 2 * z)) / (r / 2)
def kernel (r q t : ℝ) := soft r (q - t) - soft r (-q - t)
def tent (q t : ℝ) := max (q - t) 0 - max (-q - t) 0

theorem soft_nonneg {r : ℝ} (hr : 2 ≤ r) (z : ℝ) : 0 ≤ soft r z :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (exp_pos _).le)) (by linarith)

theorem soft_neg (r z : ℝ) (hr : 2 ≤ r) : soft r z = z + soft r (-z) := by
  have e : 1 + exp (r / 2 * z) =
      exp (r / 2 * z) * (1 + exp (r / 2 * -z)) := by
    rw [mul_add, mul_one, ← exp_add, show r / 2 * z + r / 2 * -z = 0 by ring, exp_zero,
      add_comm]
  rw [soft, e, log_mul (by positivity) (by positivity), log_exp, add_div, soft]
  have : 0 < r := by linarith
  field_simp

theorem soft_major {r z : ℝ} (hr : 2 ≤ r) (hz : z ≤ 0) : soft r z ≤ exp z := by
  have hr' : 1 ≤ r / 2 := by linarith
  rw [soft, div_le_iff₀ (by linarith : 0 < r / 2)]
  calc
    _ ≤ 1 + exp (r / 2 * z) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = exp (r / 2 * z) := by ring
    _ ≤ exp z := exp_le_exp.mpr (by nlinarith)
    _ ≤ _ := le_mul_of_one_le_right (exp_pos _).le hr'

theorem soft_bound {r : ℝ} (hr : 2 ≤ r) (z : ℝ) : soft r z ≤ exp z := by
  rcases le_total z 0 with hz|hz
  · exact soft_major hr hz
  rw [soft_neg r z hr]
  exact (add_le_add_right ((soft_major hr (neg_nonpos.mpr hz)).trans
    (Real.exp_le_one_iff.mpr (by linarith))) z).trans (add_one_le_exp z)

private theorem soft_small (z : ℝ) (hz : z ≤ 0) :
    Tendsto (fun r => soft r z) atTop (𝓝 0) := by
  have h : Tendsto (fun r : ℝ => 2 / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with r hr using soft_nonneg hr z
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
  have hr' : 0 < r := by linarith
  rw [soft, div_le_iff₀ (by linarith : 0 < r / 2),
    show 2 / r * (r / 2) = 1 by field_simp]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [add_sub_cancel_left]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)

theorem soft_limit (z : ℝ) : Tendsto (fun r => soft r z) atTop (𝓝 (max z 0)) := by
  rcases le_total z 0 with hz|hz
  · rw [max_eq_right hz]
    exact soft_small z hz
  rw [max_eq_left hz]
  have h := (soft_small (-z) (by linarith)).const_add z
  rw [add_zero] at h
  exact h.congr' ((eventually_ge_atTop 2).mono fun r hr => (soft_neg r z hr).symm)

theorem kernel_bound {r : ℝ} (hr : 2 ≤ r) (q t : ℝ) :
    |kernel r q t| ≤ (exp q + exp (-q)) * exp (-t) := by
  rw [kernel, add_mul, ← exp_add, ← exp_add, ← sub_eq_add_neg, ← sub_eq_add_neg]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (soft_nonneg hr _), abs_of_nonneg (soft_nonneg hr _)]
  exact add_le_add (soft_bound hr _) (soft_bound hr _)

theorem kernel_limit (q t : ℝ) :
    Tendsto (fun r => kernel r q t) atTop (𝓝 (tent q t)) :=
  (soft_limit (q - t)).sub (soft_limit (-q - t))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
