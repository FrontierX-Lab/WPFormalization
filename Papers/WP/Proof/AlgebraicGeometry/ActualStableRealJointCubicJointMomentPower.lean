import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstMoments
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFirstProbe
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSingleAxis

/-! Divided powers of the squared length in the successive box integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology

variable {g n m : ℕ}

def momentPower (j : ℕ) (z : ℝ) : ℝ := z ^ j / (j.factorial : ℝ)

theorem power_length_integral (j : ℕ) (R c : ℝ) :
    (∫ x in (0 : ℝ)..R, x * (c * momentPower j (x ^ 2 / 2))) =
      c * momentPower (j + 1) (R ^ 2 / 2) := by
  simp only [momentPower, mul_div_assoc', ← div_mul_eq_mul_div]
  have hi : Continuous (fun x : ℝ => x * (c / j.factorial * (x ^ 2 / 2) ^ j)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => step_primitive j (c / j.factorial) x) (hi.intervalIntegrable 0 R)]
  simp [Nat.factorial_succ, div_div, mul_comm]

theorem power_layer (j r : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ z in Ioc (0 : ℝ) (3 * s), momentPower (j+1) z *
        -iteratedDeriv (r+2) (rise s) z) =
      (∫ z, iteratedDeriv (r+1) (rise s) z * baseWeight j z) / (j+1).factorial := by
  have he (z : ℝ) : momentPower (j+1) z * -iteratedDeriv (r+2) (rise s) z =
      -(iteratedDeriv (r+2) (rise s) z * z^(j+1)) / (j+1).factorial := by
    unfold momentPower
    ring
  simp_rw [he]
  rw [integral_div, integral_neg, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 3*s)]
  have hp (x : ℝ) : HasDerivAt (fun z : ℝ => z^(j+1)) (baseWeight j x) x := by
    convert (hasDerivAt_id' x).pow (j+1) using 1
    simp [baseWeight]
  rw [intervalIntegral.integral_eq_integral_of_support_subset,
    order_parts hs r hp (base_continuous j), neg_neg]
  intro z hz
  have hm : z ∈ Ioo (s / 2) (3 * s) := by
    by_contra hn
    exact left_ne_zero_of_mul hz (order_rise_off hs hn (r+1))
  exact ⟨(half_pos hs).trans hm.1, hm.2.le⟩

theorem power_layer_limit (j r : ℕ) :
    Tendsto (fun s => ∫ z in Ioc (0 : ℝ) (3 * s), momentPower (j+1) z *
      -iteratedDeriv (r+2) (rise s) z) (𝓝[>] 0) (𝓝 (if j = r then (-1 : ℝ)^r else 0)) := by
  have h := (order_moment_limit r j).div_const ((j+1).factorial : ℝ)
  have he : (if j = r then orderWeight r else 0) / ((j+1).factorial : ℝ) =
      if j = r then (-1 : ℝ)^r else 0 := by
    by_cases hj : j = r
    · subst j
      simp only [ite_true, orderWeight]
      field_simp
    simp [hj]
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (power_layer j r hs).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
