import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogRise
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogLayers

/-! Compare the shrinking annuli with the logarithmic height at the collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge



def scale (r : ℝ) := (1 - Real.log r) * (1 + Real.log (1 - Real.log r))

def normal (ρ : E → ℝ) (x : E) :=
  (ρ x * scale (ρ x))⁻¹ • fderiv ℝ ρ x

def coefficient (n : ℕ) (r : ℝ) := deriv (rise (radius n / 4)) r * (r * scale r)

theorem scale_pos {r : ℝ} (h : 0 < r) (hr : r ≤ 1) : 0 < scale r := by
  have hd : 1 ≤ 1 - Real.log r := by linarith [Real.log_nonpos h.le hr]
  have he := Real.log_nonneg hd
  exact mul_pos (zero_lt_one.trans_le hd) (by positivity)

theorem coefficient_bound {B : ℝ}
    (hB : ∀ x, ‖fderiv ℝ Real.smoothTransition x‖ ≤ B) {n : ℕ} {r : ℝ}
    (h : radius n / 4 < r) (hr : r < radius n / 2) :
    step n * |coefficient n r| ≤ 2 * B := by
  have hu : 0 < radius n / 4 := div_pos (radius_pos n) (by norm_num)
  have hp := hu.trans h
  have hl : r ≤ 1 := by linarith [radius_le n]
  have hs : step n * scale r ≤ 1 := step_scaled h.le hl
  have ha := rise_slope (y := r) hu hB
  have hh : |deriv (rise (radius n / 4)) r| * r ≤ 2 * B := by
    linarith [mul_le_mul_of_nonneg_left hr.le (abs_nonneg (deriv (rise (radius n / 4)) r))]
  rw [coefficient,abs_mul,abs_of_pos (mul_pos hp (scale_pos hp hl))]
  calc
    _ = step n * scale r * (|deriv (rise (radius n / 4)) r| * r) := by ring
    _ ≤ _ := (mul_le_of_le_one_left (by positivity) hs).trans hh

theorem normal_eq {n : ℕ} {ρ : E → ℝ} {x : E} (h : DifferentiableAt ℝ ρ x)
    (hx : x ∈ layer ρ n) :
    fderiv ℝ (rise (radius n / 4) ∘ ρ) x = coefficient n (ρ x) • normal ρ x := by
  have he : ρ x ∈ Ioo (radius n / 4) (radius n / 2) := hx
  have hp : 0 < ρ x := (div_pos (radius_pos n) (by norm_num)).trans he.1
  have hh : ρ x ≤ 1 := by linarith [he.2,radius_le n]
  rw [rise_lift h,coefficient,normal,smul_smul,mul_assoc,
    mul_inv_cancel₀ (mul_pos hp (scale_pos hp hh)).ne',mul_one]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak.Annuli
