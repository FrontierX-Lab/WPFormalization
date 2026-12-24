import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutZeta

/-! Closed Bernoulli coefficients of the reflected logarithmic moments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

theorem at_origin (n : ℕ) :
    moment n 0 = n.factorial * ((2 : ℝ) ^ (n+1) - 1) * zs n := by
  have h (z : ℝ) (hz : z ∈ Ioi (0 : ℝ)) :
      z ^ n * fourMarkedGapLogarithm 0 z = logSeries n (1/2) z - logSeries n 1 z := by
    have hz' : 0 < z := hz
    let q := Real.exp (-z / 2)
    have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hq' : 0 < q := Real.exp_pos _
    have hs : Real.exp (-1 * z) = q ^ 2 := by
      unfold q
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold fourMarkedGapLogarithm logSeries
    rw [zero_sub,show -(1 / 2 : ℝ) * z = -z / 2 by ring,hs]
    change z ^ n * Real.log (1 + q) =
      z ^ n * -Real.log (1 - q) - z ^ n * -Real.log (1 - q ^ 2)
    rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring,
      Real.log_mul (sub_pos.mpr hq).ne' (by positivity)]
    ring
  rw [moment,setIntegral_congr_fun measurableSet_Ioi h,
    integral_sub (series_integrable n (by norm_num : (0 : ℝ) < 1/2))
      (series_integrable n (by norm_num : (0 : ℝ) < 1)),
    series_integral n (by norm_num : (0 : ℝ) < 1/2),
    series_integral n (by norm_num : (0 : ℝ) < 1),div_pow,one_pow,
    div_one,one_div,div_inv_eq_mul]
  ring

def evenZeta (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k+2) * 2 ^ (2*(k+1)-1) * Real.pi ^ (2*(k+1)) *
    (bernoulli (2*(k+1)) : ℝ) / (2*(k+1)).factorial

theorem even_zs (k : ℕ) : zs (2*k) = evenZeta k := by
  have h := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat (Nat.succ_ne_zero k))
  have e : 2*k+2 = 2*(k+1) := by omega
  apply (zsum (2*k)).unique
  simp only [Finset.range_one,Finset.sum_singleton,Nat.cast_zero,zero_pow
    (by omega : 2*(k+1) ≠ 0),div_zero,sub_zero,Nat.cast_add_one] at h
  simp only [e]
  exact h

theorem even_origin (k : ℕ) :
    moment (2*k) 0 = (2*k).factorial * ((2 : ℝ) ^ (2*k+1) - 1) * evenZeta k := by
  rw [at_origin,even_zs]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
