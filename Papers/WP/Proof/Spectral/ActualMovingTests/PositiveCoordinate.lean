import Papers.WP.Proof.Spectral.ActualMovingTests.Coordinate
import Papers.WP.Proof.Spectral.ActualMovingTests.Moment
import Mathlib
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.MultiplierExistence
  WP.V5.Spectral.MultiplierProperties
open scoped Topology

/-- Differentiation of the SAME actual cosh integral, with an explicit
locally uniform integrable derivative bound. No new test or measure. -/
lemma imaginaryValue_integral_derivative (b : HuangMultiplier) (τ : ℝ) :
    Integrable (fun u => b.h u*u*Real.sinh (τ*u)) ∧
      HasDerivAt b.imaginaryValue (∫ u, b.h u*u*Real.sinh (τ*u)) τ := by
  let R : ℝ := |τ|+1
  let B : ℝ → ℝ := fun u => b.h u * (|u| * |Real.sinh (R*u)|)
  have hR : 0<R := by dsimp [R];positivity
  have hI : Integrable B := integrable_h_mul b _ (by fun_prop)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u : ℝ => b.h u*Real.cosh (s*u))
    (F' := fun s u : ℝ => b.h u*u*Real.sinh (s*u))
    (bound := B) (Metric.ball_mem_nhds τ zero_lt_one)
  · exact Eventually.of_forall fun s => (integrable_h_cosh b s).aestronglyMeasurable
  · exact integrable_h_cosh b τ
  · have hh := continuous_h b
    have hd : Continuous (fun u : ℝ => b.h u*u*Real.sinh (τ*u)) := by fun_prop
    exact hd.aestronglyMeasurable
  · apply Eventually.of_forall
    intro u s hs
    have hs' : |s-τ| < 1 := by simpa only [Metric.mem_ball,Real.dist_eq] using hs
    have hab : |s| ≤ R := by
      dsimp [R]
      have hh : |s| ≤ |s-τ| + |τ| := by simpa only [sub_add_cancel] using abs_add_le (s-τ) τ
      linarith
    have hsin : |Real.sinh (s*u)| ≤ |Real.sinh (R*u)| := by
      rw [Real.abs_sinh,Real.abs_sinh]
      apply Real.sinh_le_sinh.mpr
      rw [abs_mul,abs_mul,abs_of_pos hR]
      exact mul_le_mul_of_nonneg_right hab (abs_nonneg u)
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (multiplier_h_nonneg b u)]
    calc
      b.h u*|u| * |Real.sinh (s*u)| ≤ b.h u*|u| * |Real.sinh (R*u)| :=
        mul_le_mul_of_nonneg_left hsin (mul_nonneg (multiplier_h_nonneg b u) (abs_nonneg u))
      _ = B u := by dsimp [B];ring
  · exact hI
  · apply Eventually.of_forall
    intro u s hs
    have hh := (((hasDerivAt_id s).mul_const u).cosh).const_mul (b.h u)
    convert hh using 1 <;> first | rfl | (simp only [id_eq,one_mul];ring)

/-- Exact positive-t source derivative. The literal sqrt coordinate is
not asserted differentiable at0 or on its flat negative branch. -/
lemma coordinate_hasDerivAt_pos (b : HuangMultiplier) {t : ℝ} (ht : 0<t) :
    HasDerivAt (coordinate b)
      ((∫ u, b.h u*u*Real.sinh (Real.sqrt t*u))/(2*Real.sqrt t)) t := by
  have hh := (imaginaryValue_integral_derivative b (Real.sqrt t)).2.comp t
    (Real.hasDerivAt_sqrt ht.ne')
  convert hh using 1 <;> first | rfl | simp only [div_eq_mul_inv,one_mul]

/-- Uniform actual first-derivative lower bound, and hence positivity,
from the SAME strictly positive second moment. Valid for every t>0. -/
lemma coordinate_derivative_lower_bound (b : HuangMultiplier) {t : ℝ} (ht : 0<t) :
    (∫ u, b.h u*u^2)/2 ≤ deriv (coordinate b) t ∧ 0<deriv (coordinate b) t := by
  have hτ : 0<Real.sqrt t := Real.sqrt_pos.mpr ht
  have hi := (imaginaryValue_integral_derivative b (Real.sqrt t)).1
  have hpoint : ∀ u : ℝ, Real.sqrt t*u^2 ≤ u*Real.sinh (Real.sqrt t*u) := by
    intro u
    by_cases hu : 0≤u
    · have hs := Real.self_le_sinh_iff.mpr (mul_nonneg hτ.le hu)
      have hh := mul_le_mul_of_nonneg_left hs hu
      nlinarith
    · have hu' : u≤0 := le_of_not_ge hu
      have hs := Real.sinh_le_self_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hτ.le hu')
      have hh := mul_le_mul_of_nonpos_left hs hu'
      nlinarith
  have hnum : Real.sqrt t*(∫ u, b.h u*u^2) ≤ ∫ u, b.h u*u*Real.sinh (Real.sqrt t*u) := by
    rw [←integral_const_mul]
    apply integral_mono ((second_moment_integrable b).const_mul _) hi
    intro u
    have hh := mul_le_mul_of_nonneg_left (hpoint u) (multiplier_h_nonneg b u)
    nlinarith
  have hlower : (∫ u, b.h u*u^2)/2 ≤ deriv (coordinate b) t := by
    rw [(coordinate_hasDerivAt_pos b ht).deriv]
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<2) (mul_pos (by norm_num) hτ)).mpr
    nlinarith
  exact ⟨hlower,(half_pos (second_moment_pos b)).trans_le hlower⟩

#print axioms imaginaryValue_integral_derivative
#print axioms coordinate_hasDerivAt_pos
#print axioms coordinate_derivative_lower_bound
end WP.V5.Spectral.ActualMovingTests
