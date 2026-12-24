import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeckOrbit
import Papers.WP.Proof.Local.ConformalWitness.CuspPuncturedDisk.AnalyticCoordinate

/-! The standard exponential cusp parameter gives the complete logarithmic density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter
open scoped Topology ContDiff MatrixGroups Matrix.Norms.Elementwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
open WP.V5.Local WP.V5.Local.Representation

namespace Physical.Liouville

open Metric

open Function.Periodic
open scoped Real
variable {z : ℂ} {a Q : ℂ → ℂ} {h : ℝ}

theorem q_derivative (h : ℝ) (z : ℂ) :
    HasDerivAt (qParam h) (qParam h z * (2 * π * Complex.I / h)) z := by
  let c : ℂ := 2 * π * Complex.I / h
  have hd := ((hasDerivAt_id z).const_mul c).cexp
  convert hd using 1 <;> simp [qParam, c, div_mul_eq_mul_div]
  rfl

theorem q_norm (hp : 0 < h) (hd : DifferentiableAt ℂ a z)
    (he : Q =ᶠ[𝓝 z] qParam h ∘ a) :
    ‖deriv Q z‖ = ‖Q z‖ * (2 * π / h) * ‖deriv a z‖ := by
  have ht := (q_derivative h (a z)).comp z hd.hasDerivAt
  rw [he.deriv_eq, ht.deriv, he.self_of_nhds, Function.comp_apply, norm_mul, norm_mul, norm_div,
    norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hp.le]
  norm_num

theorem cusp_density (hp : 0 < h) (hd : DifferentiableAt ℂ a z)
    (hy : 0 < (a z).im) (hn : deriv a z ≠ 0) (he : Q =ᶠ[𝓝 z] qParam h ∘ a) :
    cuspLog Q z = Holonomy.Goldman.Periods.chartDensity (Complex.log (deriv a z)) (a z).im := by
  have hc : 0 < 2 * π / h := by positivity
  have hq : ‖Q z‖ ≠ 0 := by
    rw [he.self_of_nhds]
    exact norm_ne_zero_iff.mpr (qParam_ne_zero _)
  have hl : Real.log ‖Q z‖ = -(2 * π / h * (a z).im) := by
    rw [he.self_of_nhds, Function.comp_apply, norm_qParam, Real.log_exp]
    ring
  have hm : Real.log (Real.log ‖Q z‖) = Real.log (2 * π / h) + Real.log (a z).im := by
    rw [hl, Real.log_neg_eq_log, Real.log_mul hc.ne' hy.ne']
  rw [cuspLog, q_norm hp hd he, Real.log_mul (mul_ne_zero hq hc.ne') (norm_ne_zero_iff.mpr hn),
    Real.log_mul hq hc.ne', hm, Holonomy.Goldman.Periods.chartDensity, Complex.log_re]
  ring

end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
