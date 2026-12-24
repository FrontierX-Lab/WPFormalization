import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! The density in Curien–Le Gall, Proposition 3, simplifies on the
support of the two end windows and their common tail minimum. This
removes the small killed-kernel subtraction before taking the limit. -/

noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology

namespace WP.V5.Brownian.TangentCoding

private def CLGHeat (s r : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(r^2) / (2*s))

private def CLGWindowDensity (T s x y : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi * T^3) / (2*x*y) *
    (CLGHeat s (y-x) - CLGHeat s (x+y))

private def CLGMinimumDensity (s x y z : ℝ) : ℝ :=
  (2*(x+y-2*z)/s) * Real.exp (-((x+y-2*z)^2-(y-x)^2)/(2*s)) /
    ((1-Real.exp (-2*x*y/s)) * (1/x+1/y-2*z/(x*y)))

/-- The product from Proposition 3, with the exact support of the
plane tail minimum below the two window endpoints. -/
def clgPrintedLifetimeDensity (T s x y z : ℝ) : ℝ :=
  if 0 < z ∧ z < min x y then
    CLGWindowDensity T s x y * CLGMinimumDensity s x y z
  else 0

/-- The same density written without cancellation of small quantities. -/
def clgLifetimeDensity (T s x y z : ℝ) : ℝ :=
  if 0 < z ∧ z < min x y then
    (T/s) * Real.sqrt (T/s) * Real.exp (-(x+y-2*z)^2/(2*s))
  else 0

private theorem CLGHeat_add (s x y : ℝ) (hs : 0 < s) :
    CLGHeat s (x+y) = CLGHeat s (y-x) * Real.exp (-2*x*y/s) := by
  have hExp : -(x+y)^2/(2*s) = -(y-x)^2/(2*s) + (-2*x*y/s) := by
    field_simp
    ring
  unfold CLGHeat
  rw [hExp,Real.exp_add]
  ring

theorem clgPrintedLifetimeDensity_eq (T s x y z : ℝ) (hT : 0 < T) (hs : 0 < s) :
    clgPrintedLifetimeDensity T s x y z = clgLifetimeDensity T s x y z := by
  unfold clgPrintedLifetimeDensity clgLifetimeDensity
  split_ifs with hz
  · have hm := lt_min_iff.mp hz.2
    have hx : 0 < x := hz.1.trans hm.1
    have hy : 0 < y := hz.1.trans hm.2
    have hW : 0 < x+y-2*z := by linarith only [hm.1,hm.2]
    have hu : 0 < 1-Real.exp (-2*x*y/s) := by
      have h : -2*x*y/s < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hx) hy) hs
      exact sub_pos.mpr (Real.exp_lt_one_iff.mpr h)
    have hCoeff : 1/x+1/y-2*z/(x*y) = (x+y-2*z)/(x*y) := by
      field_simp
      ring
    have hKilled : CLGHeat s (y-x) - CLGHeat s (x+y) =
        CLGHeat s (y-x) * (1-Real.exp (-2*x*y/s)) := by
      rw [CLGHeat_add s x y hs]
      ring
    have hExp : Real.exp (-(y-x)^2/(2*s)) *
        Real.exp (-((x+y-2*z)^2-(y-x)^2)/(2*s)) =
        Real.exp (-(x+y-2*z)^2/(2*s)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hRad : Real.sqrt (2*Real.pi*T^3) =
        (T/s*Real.sqrt (T/s)) * (Real.sqrt (2*Real.pi*s) * s) := by
      have hArg : 2*Real.pi*T^3 = (T/s) * ((2*Real.pi*s) * T^2) := by
        field_simp
      rw [hArg, Real.sqrt_mul (div_nonneg hT.le hs.le),
        Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi*s), Real.sqrt_sq hT.le]
      field_simp
    unfold CLGWindowDensity CLGMinimumDensity
    rw [hKilled,hCoeff]
    unfold CLGHeat
    rw [hRad,← hExp]
    generalize Real.exp (-2*x*y/s) = d at hu ⊢
    field_simp [ne_of_gt hW, ne_of_gt hu, ne_of_gt (Real.sqrt_pos.2 (by positivity :
      0 < 2*Real.pi*s))]
  · rfl

/-- The single multiplicative factor controls the true window density
uniformly over all possible endpoint heights and tail minima. -/
theorem clgLifetimeDensity_nonneg_le (T s x y z : ℝ) (hT : 0 < T) (hs : 0 < s) :
    0 ≤ clgLifetimeDensity T s x y z ∧
    clgLifetimeDensity T s x y z ≤ (T/s)*Real.sqrt (T/s) := by
  unfold clgLifetimeDensity
  split_ifs
  · have hp : 0 ≤ (T/s)*Real.sqrt (T/s) := by positivity
    have he : Real.exp (-(x+y-2*z)^2/(2*s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    exact ⟨by positivity, mul_le_of_le_one_right hp he⟩
  · exact ⟨le_rfl, by positivity⟩

/-- The duration divided by the remaining gap tends to one for fixed
end windows and diverging excursion duration. -/
theorem tendsto_clgLifetimeGapFraction (c : ℝ) :
    Tendsto (fun T : ℝ => T/(T-c)) atTop (𝓝 1) := by
  have hGap : Tendsto (fun T : ℝ => T-c) atTop atTop := by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [eventually_ge_atTop (r+c)] with T hT
    linarith
  have hInv := tendsto_inv_atTop_zero.comp hGap
  have h : Tendsto (fun T : ℝ => 1 + c*(T-c)⁻¹) atTop (𝓝 (1+c*0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hInv)
  have he : (fun T : ℝ => 1+c*(T-c)⁻¹) =ᶠ[atTop] fun T => T/(T-c) := by
    filter_upwards [eventually_gt_atTop c] with T hT
    field_simp [sub_ne_zero.mpr hT.ne']
    ring
  simpa only [mul_zero, add_zero] using h.congr' he

/-- At every fixed admissible pair of endpoints and interior minimum,
the true ratio converges to 1 as the excursion duration increases. -/
theorem tendsto_clgLifetimeDensity (c x y z : ℝ) (hz : 0 < z ∧ z < min x y) :
    Tendsto (fun T : ℝ => clgLifetimeDensity T (T-c) x y z) atTop (𝓝 1) := by
  have hGap : Tendsto (fun T : ℝ => T-c) atTop atTop := by
    apply tendsto_atTop.mpr
    intro r
    filter_upwards [eventually_ge_atTop (r+c)] with T hT
    linarith
  have hInv := tendsto_inv_atTop_zero.comp hGap
  have hRatio := tendsto_clgLifetimeGapFraction c
  have hSqrt : Tendsto (fun T : ℝ => Real.sqrt (T/(T-c))) atTop (𝓝 1) := by
    have hCont : Tendsto Real.sqrt (𝓝 (1:ℝ)) (𝓝 (Real.sqrt 1)) :=
      Real.continuous_sqrt.continuousAt
    simpa only [Function.comp_def, Real.sqrt_one] using hCont.comp hRatio
  have hArg : Tendsto (fun T : ℝ => -(x+y-2*z)^2/(2*(T-c))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -(x+y-2*z)^2/2)).mul hInv
    have hEq (T : ℝ) : -(x+y-2*z)^2/(2*(T-c)) = (-(x+y-2*z)^2/2)*(T-c)⁻¹ := by
      rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
      ring
    simpa only [hEq, Function.comp_def, mul_zero] using h
  have hExp : Tendsto (fun T : ℝ => Real.exp (-(x+y-2*z)^2/(2*(T-c)))) atTop (𝓝 1) := by
    have hCont : Tendsto Real.exp (𝓝 (0:ℝ)) (𝓝 (Real.exp 0)) :=
      Real.continuous_exp.continuousAt
    simpa only [Function.comp_def, Real.exp_zero] using hCont.comp hArg
  simpa only [clgLifetimeDensity, ite_eq_left hz, one_mul] using (hRatio.mul hSqrt).mul hExp

/-- The error budget of the total-variation estimate vanishes uniformly
over the original compact-window readout. -/
theorem tendsto_clgLifetimeEnvelope_error (c : ℝ) :
    Tendsto (fun T : ℝ => (T/(T-c))*Real.sqrt (T/(T-c))-1) atTop (𝓝 0) := by
  have hRatio := tendsto_clgLifetimeGapFraction c
  have hCont : Tendsto Real.sqrt (𝓝 (1:ℝ)) (𝓝 (Real.sqrt 1)) := Real.continuous_sqrt.continuousAt
  have hSqrt := hCont.comp hRatio
  simpa only [Function.comp_def,Real.sqrt_one,one_mul,sub_self] using
    (hRatio.mul hSqrt).sub (tendsto_const_nhds (x := (1:ℝ)))

end WP.V5.Brownian.TangentCoding
