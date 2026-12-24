import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextOrderTransfer

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

def inverseRow (u : ℕ → ℝ) (m : ℕ) :=
  ∑ j ∈ Finset.range (m + 1), (rationalKernel j : ℝ) * u (m - j)

theorem forward_inverse (u : ℕ → ℝ) (m : ℕ) : forwardRow (inverseRow u) m = u m := by
  let K := PowerSeries.mk (fun j => (rationalKernel j : ℝ))
  let T := PowerSeries.mk (fun j => (rationalTheta j : ℝ))
  have htk : T * K = 1 := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h := congrArg (Rat.cast (K := ℝ)) (rational_convolution n)
    push_cast at h
    simpa only [T, K, PowerSeries.coeff_mk, PowerSeries.coeff_one,
      apply_ite (Rat.cast (K := ℝ)), Rat.cast_one, Rat.cast_zero] using h
  have hi : PowerSeries.mk (inverseRow u) = K * PowerSeries.mk u := by
    ext n
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [K, PowerSeries.coeff_mk, inverseRow]
  have h : PowerSeries.mk (inverseRow u) * T = PowerSeries.mk u := by
    rw [hi, mul_comm _ T, ← mul_assoc, htk, one_mul]
  have hc := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  simpa only [T, PowerSeries.coeff_mk, forwardRow, mul_comm] using hc

def orderNumerator (d : ℕ) (W : ℕ → ℝ) : ℕ → ℝ :=
  inverseRow (fun m => ratioWeight (2 * (d : ℝ) + 1) m * forwardRow W (m + 1))

/-- A sufficient criterion in the child coefficients alone. The numerator
uses the exact rational inverse of the same positive convolution. -/
def ChildOrder (d : ℕ) (W : ℕ → ℝ) : Prop :=
  ∀ i < d, ∀ j < d, i ≤ j →
    orderNumerator d W j * W i ≤ orderNumerator d W i * W j

theorem forward_weighted_minor {d : ℕ} {W : ℕ → ℝ} (h : ChildOrder d W)
    (m : ℕ) (hm : m + 1 < d) :
    ratioWeight (2 * (d : ℝ) + 1) (m + 1) * forwardRow W (m + 2) * forwardRow W m ≤
      ratioWeight (2 * (d : ℝ) + 1) m * forwardRow W (m + 1) ^ 2 := by
  have hs := forward_preserves_order (orderNumerator d W) W m
    (fun i hi j hj => h i (by omega) j (by omega))
  simp only [orderNumerator, forward_inverse] at hs
  convert hs using 1
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
