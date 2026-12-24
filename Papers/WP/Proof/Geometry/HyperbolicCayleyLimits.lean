import Math.Geometry.HyperbolicCayley
import Mathlib.Topology.Algebra.Order.Field

noncomputable section
open scoped UpperHalfPlane Topology
open Complex Set Filter

namespace WP.Geometry.HyperbolicBoundary

/-- A quantitative estimate for convergence to the actual positive ideal
endpoint, uniform in the real part of the upper-half-plane point. -/
theorem norm_cayley_sub_one_le (z : ℍ) : ‖cayley z - 1‖ ≤ 2 / (z.im + 1) := by
  have he : cayley z - 1 = (-2 * I) / ((z : ℂ) + I) := by
    rw [cayley, div_sub' (cayley_denominator_ne_zero z)]
    congr 1
    ring
  rw [he, norm_div]
  norm_num only [norm_mul, norm_neg, Complex.norm_two, Complex.norm_I, mul_one]
  have hle : z.im + 1 ≤ ‖(z : ℂ) + I‖ := by
    simpa only [Complex.add_im, UpperHalfPlane.coe_im, Complex.I_im] using
      Complex.im_le_norm ((z : ℂ) + I)
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith [z.im_pos]) hle

/-- Every actual upper-half-plane curve whose height tends to infinity tends
under Cayley to the positive real endpoint of the unit circle. -/
theorem cayley_tendsto_of_im_atTop {α : Type*} {l : Filter α} (f : α → ℍ)
    (h : Tendsto (fun x => (f x).im) l atTop) : Tendsto (fun x => cayley (f x)) l (𝓝 1) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun x => norm_nonneg _) (fun x => norm_cayley_sub_one_le (f x))
    ((tendsto_atTop_add_const_right l 1 h).const_div_atTop 2)

/-- The negative endpoint is the actual limit as the original complex point
tends to zero; this is a genuine limit in the closed-disc compactification. -/
theorem cayley_tendsto_of_coe_zero {α : Type*} {l : Filter α} (f : α → ℍ)
    (h : Tendsto (fun x => ((f x : ℍ) : ℂ)) l (𝓝 0)) :
    Tendsto (fun x => cayley (f x)) l (𝓝 (-1)) := by
  have hc := (h.sub (tendsto_const_nhds (x := I))).div (h.add tendsto_const_nhds)
    (show (0 : ℂ) + I ≠ 0 by simp)
  convert hc using 1
  · funext x
    rfl
  · simp

end WP.Geometry.HyperbolicBoundary
