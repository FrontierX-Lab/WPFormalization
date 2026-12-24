import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-! Harmonic evaluation by a smooth radial density, with the complex orientation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace Radial

variable {f : ℂ → ℝ} {R r : ℝ}

theorem angular (hr : 0 ≤ r) (hf : HarmonicOnNhd f (closedBall 0 r)) :
    (∫ θ in Ioo (-π) π, f (Complex.polarCoord.symm (r, θ))) = 2 * π * f 0 := by
  have hh : HarmonicOnNhd f (closedBall 0 |r|) := by rwa [abs_of_nonneg hr]
  have he := hh.circleAverage_eq
  rw [Real.circleAverage_eq_integral_add (-π), smul_eq_mul, ← div_eq_inv_mul,
    div_eq_iff (by positivity), mul_comm (f 0)] at he
  rw [intervalIntegral.integral_comp_add_right (fun θ => f (circleMap 0 r θ)), zero_add,
    show 2 * π + -π = π by ring,
    intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le)] at he
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  convert he using 1
  apply integral_congr_ae
  filter_upwards with θ
  simp [circleMap, Complex.exp_ofReal_mul_I]

/-- A radial density is the derivative of a normalized cutoff in the squared radius. -/
structure Profile (R : ℝ) where
  positive : 0 < R
  level : ℝ → ℝ
  density : ℝ → ℝ
  continuous : Continuous density
  diff : ∀ t, HasDerivAt level (density t) t
  start : level 0 = 0
  finish : level (R ^ 2) = 1
  outside : ∀ t, R ^ 2 < t → density t = 0

variable (P : Profile R)

def kernel (z : ℂ) : ℝ := P.density (‖z‖ ^ 2) / π

theorem outside {z : ℂ} (hz : R < ‖z‖) : kernel P z = 0 := by
  rw [kernel, P.outside _ (pow_lt_pow_left₀ hz P.positive.le (by decide)), zero_div]

theorem mass :
    (∫ r in Ioc 0 R, P.density (r ^ 2) * (2 * r)) = 1 := by
  have hh (r : ℝ) : HasDerivAt (fun t => P.level (t ^ 2))
      (P.density (r ^ 2) * (2 * r)) r := by
    simpa [Function.comp_def] using (P.diff _).comp r ((hasDerivAt_id' r).pow 2)
  have hi : Continuous (fun r => P.density (r ^ 2) * (2 * r)) :=
    (P.continuous.comp (continuous_id.pow 2)).mul (continuous_const.mul continuous_id)
  rw [← intervalIntegral.integral_of_le P.positive.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hh r)
      (hi.intervalIntegrable _ _), P.finish, zero_pow (by decide : 2 ≠ 0), P.start, sub_zero]

end Radial

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
