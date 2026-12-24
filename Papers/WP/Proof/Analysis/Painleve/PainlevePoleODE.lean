import Papers.WP.Proof.Analysis.Painleve.PainlevePoleAnalytic
import Papers.WP.Proof.Analysis.Painleve.PainleveLocalODE
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
namespace WP.Analysis.PainlevePole
open FormalMultilinearSeries Filter
open scoped NNReal ENNReal Topology

theorem shifted_regular_hasSum {p c z : ℂ} (hz : z ∈ Metric.ball p (radius p c))
    (hzp : z ≠ p) :
    HasSum (fun n => coefficient p c (n + 2) * (z - p) ^ n)
      ((z - p)⁻¹ ^ 2 * regular p c z) := by
  have h := (hasSum_nat_add_iff' 2).mpr (regular_hasSum hz)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    coefficient_zero, coefficient_one, zero_mul, add_zero, sub_zero] at h
  convert h.mul_left ((z - p)⁻¹ ^ 2) using 1
  funext n
  rw [pow_add]
  have hw : z - p ≠ 0 := sub_ne_zero.mpr hzp
  field_simp

theorem regular_ode {p c z : ℂ} (hz : z ∈ Metric.ball p (radius p c))
    (hzp : z ≠ p) :
    deriv (deriv (regular p c)) z =
      12 * ((z - p)⁻¹ ^ 2 * regular p c z) + 6 * regular p c z ^ 2 - 6 * z := by
  have hh : z - p ∈ Metric.eball (0 : ℂ) (radius p c : ℝ≥0∞) := by
    simpa [Metric.eball_coe, Metric.mem_ball, dist_eq_norm] using hz
  have hd := (regular_second_deriv_series p c).hasSum hh
  simp only [ofScalars_apply_eq, smul_eq_mul, add_sub_cancel] at hd
  have hrhs := ((shifted_regular_hasSum hz hzp).mul_left 12 |>.add
    ((convolution_hasSum hz).mul_left 6)).sub
      ((PainleveLocal.forcing_hasSum p (z - p)).mul_left 6)
  simp only [add_sub_cancel] at hrhs
  apply hd.unique
  convert hrhs using 1
  funext n
  have h := coefficient_recursion p c n
  linear_combination h * (z - p) ^ n

/-- An actual meromorphic pole chart. Its assigned value at the pole is irrelevant
to the analytic and differential assertions on the punctured disk. -/
def solution (p c z : ℂ) : ℂ := (z - p) ^ (-2 : ℤ) + regular p c z

theorem solution_analytic {p c z : ℂ} (hz : z ∈ Metric.ball p (radius p c))
    (hzp : z ≠ p) : AnalyticAt ℂ (solution p c) z := by
  have hi : AnalyticAt ℂ (fun w : ℂ => w - p) z := by fun_prop
  exact (hi.zpow (sub_ne_zero.mpr hzp)).add (regular_analytic p c z hz)

theorem singular_deriv (p : ℂ) :
    deriv (fun z : ℂ => (z - p) ^ (-2 : ℤ)) =
      fun z => -2 * (z - p) ^ (-3 : ℤ) := by
  funext z
  rw [deriv_comp_sub_const (fun w : ℂ => w ^ (-2 : ℤ)) p z, deriv_zpow]
  norm_num

theorem singular_second_deriv (p z : ℂ) :
    deriv (deriv (fun z : ℂ => (z - p) ^ (-2 : ℤ))) z =
      6 * (z - p) ^ (-4 : ℤ) := by
  rw [singular_deriv, deriv_const_mul_field']
  change -2 * deriv (fun w : ℂ => (w - p) ^ (-3 : ℤ)) z = _
  rw [deriv_comp_sub_const (fun w : ℂ => w ^ (-3 : ℤ)) p z, deriv_zpow]
  norm_num
  ring

/-- The convergent Laurent chart satisfies exactly the original Painlevé I
normalization, for every nonzero displacement in its explicit disk. -/
theorem solution_ode {p c z : ℂ} (hz : z ∈ Metric.ball p (radius p c))
    (hzp : z ≠ p) :
    deriv (deriv (solution p c)) z = 6 * solution p c z ^ 2 - 6 * z := by
  have heq : deriv (solution p c) =ᶠ[𝓝 z]
      fun w => deriv (fun y : ℂ => (y - p) ^ (-2 : ℤ)) w + deriv (regular p c) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz, eventually_ne_nhds hzp] with w hw hwp
    have hs : AnalyticAt ℂ (fun y : ℂ => (y - p) ^ (-2 : ℤ)) w :=
      (analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hwp)
    exact deriv_add hs.differentiableAt (regular_analytic p c w hw).differentiableAt
  have hs : AnalyticAt ℂ (fun y : ℂ => (y - p) ^ (-2 : ℤ)) z :=
    (analyticAt_id.sub analyticAt_const).zpow (sub_ne_zero.mpr hzp)
  rw [heq.deriv_eq]
  change deriv (deriv (fun y : ℂ => (y - p) ^ (-2 : ℤ)) + deriv (regular p c)) z = _
  rw [deriv_add hs.deriv.differentiableAt
    (regular_analytic p c z hz).deriv.differentiableAt,
    singular_second_deriv, regular_ode hz hzp]
  simp only [solution, zpow_neg, zpow_ofNat, ← inv_pow]
  ring

end WP.Analysis.PainlevePole
