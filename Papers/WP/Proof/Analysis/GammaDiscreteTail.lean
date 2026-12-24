import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-! Elementary discrete tail bounds from quantitative differences. -/

noncomputable section
namespace WP.Analysis
open Real Filter
open scoped Topology

/-- A cubic step estimate is bounded by a telescoping difference of quadratic
reciprocals, uniformly from `y = 1`. -/
theorem cubic_step_le_quadratic_difference (y : ℝ) (hy : 1 ≤ y) :
    1 / y ^ 3 ≤ 2 * (1 / y ^ 2 - 1 / (y + 1) ^ 2) := by
  have hy0 : 0 < y := by linarith
  have hy1 : 0 < y + 1 := by linarith
  have hid : 2 * (1 / y ^ 2 - 1 / (y + 1) ^ 2) - 1 / y ^ 3 =
      (3 * y ^ 2 - 1) / (y ^ 3 * (y + 1) ^ 2) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (3 * y ^ 2 - 1) / (y ^ 3 * (y + 1) ^ 2) := by
    apply div_nonneg
    · nlinarith
    · positivity
  linarith

/-- A sequence tending to zero whose successive differences are bounded by
`C / (x+n)^3` has a quadratic tail bound. This is an elementary telescoping
estimate; the limit assumption is explicit and no summability assumption is
needed. -/
theorem abs_le_of_tendsto_zero_of_cubic_step (r : ℕ → ℝ) (x C : ℝ)
    (hx : 1 ≤ x) (hC : 0 ≤ C) (hlim : Tendsto r atTop (𝓝 0))
    (hstep : ∀ n : ℕ, |r n - r (n + 1)| ≤ C / (x + n) ^ 3) :
    |r 0| ≤ 2 * C / x ^ 2 := by
  let b (n : ℕ) := 2 * C / (x + n) ^ 2
  let f (n : ℕ) := |r n| - b n
  have hf : Monotone f := by
    apply monotone_nat_of_le_succ
    intro n
    have hy : 1 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have htail := mul_le_mul_of_nonneg_left
      (cubic_step_le_quadratic_difference (x + n) hy) hC
    have htail' : C / (x + n) ^ 3 ≤ b n - b (n + 1) := by
      dsimp [b]
      push_cast
      convert htail using 1 <;> ring
    have habs := (abs_sub_abs_le_abs_sub (r n) (r (n + 1))).trans (hstep n)
    dsimp [f]
    linarith
  have hxtop : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop (𝓝 0) := by
    have hp := (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hxtop
    simpa only [b, div_eq_mul_inv, mul_zero, Function.comp_apply, Pi.inv_apply] using hp.inv_tendsto_atTop.const_mul (2 * C)
  have hflim : Tendsto f atTop (𝓝 0) := by
    simpa only [abs_zero, sub_zero] using hlim.abs.sub hb
  have h := hf.ge_of_tendsto hflim 0
  simpa only [f, b, Nat.cast_zero, add_zero, sub_nonpos] using h

end WP.Analysis
