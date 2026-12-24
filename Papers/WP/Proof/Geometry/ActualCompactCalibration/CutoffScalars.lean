import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff
namespace WP.V5.Stage1.CompactCalibration

/-- One fixed, genuine smooth bump with inner radius1 and outer radius2. -/
def radialBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

def radialCutoff (t : ℝ) : ℝ := radialBump t

theorem radialCutoff_contDiff : ContDiff ℝ ∞ radialCutoff :=
  radialBump.contDiff

theorem radialCutoff_hasCompactSupport : HasCompactSupport radialCutoff :=
  radialBump.hasCompactSupport

theorem radialCutoff_bounds (t : ℝ) : 0 ≤ radialCutoff t ∧ radialCutoff t ≤ 1 :=
  ⟨radialBump.nonneg, radialBump.le_one⟩

theorem radialCutoff_one {t : ℝ} (ht : |t| ≤ 1) : radialCutoff t = 1 := by
  exact radialBump.one_of_mem_closedBall
    (by change |t-0| ≤ 1; simpa using ht)

theorem radialCutoff_zero {t : ℝ} (ht : 2 ≤ |t|) : radialCutoff t = 0 := by
  exact radialBump.zero_of_le_dist
    (by change 2 ≤ |t-0|; simpa using ht)

/-- The derivative bound is proved for this fixed actual bump, rather than
introduced as a bound field in a model specification. -/
theorem radialCutoff_derivative_bounded :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ t : ℝ, |deriv radialCutoff t| ≤ M := by
  have hc : Continuous (deriv radialCutoff) :=
    (radialCutoff_contDiff.of_le (by simp) : ContDiff ℝ 1 radialCutoff).continuous_deriv_one
  have hsupport := radialCutoff_hasCompactSupport.deriv
  have hb : BddAbove (range (fun t : ℝ => ‖deriv radialCutoff t‖)) :=
    hc.norm.bddAbove_range_of_hasCompactSupport (hsupport.comp_left norm_zero)
  rcases hb with ⟨M, hM⟩
  refine ⟨max M 1, le_max_right _ _, fun t => ?_⟩
  have ht : |deriv radialCutoff t| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (mem_range_self t)
  exact ht.trans (le_max_left _ _)

/-- Every fixed logarithmic coordinate is eventually in the unit plateau. -/
theorem radialCutoff_scaled_eventually_one (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, radialCutoff (t / (n+1 : ℝ)) = 1 := by
  obtain ⟨N : ℕ, hN⟩ := exists_nat_ge |t|
  filter_upwards [eventually_ge_atTop N] with n hn
  apply radialCutoff_one
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n+1)]
  apply (div_le_one (by positivity : (0 : ℝ) < n+1)).mpr
  exact hN.trans (by exact_mod_cast Nat.le_succ_of_le hn)

end WP.V5.Stage1.CompactCalibration
