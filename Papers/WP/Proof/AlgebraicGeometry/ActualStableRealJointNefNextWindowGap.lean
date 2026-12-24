import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextWindowPolynomial

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

theorem window_gap {z x y A B K S : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (hK : 0 < K) (hS : 0 < S)
    (hscale : windowThreshold A B ≤ (B + 4) * (K + (1 - x) * K))
    (hx : S = z * A + (1 - x) * K) (hy : y * S = z * A)
    (hind : z * (B + 4) ≤ (1 - x) * (S - K)) (hx₁ : x < 1) :
    z * B ≤ (1 - y) * (S - K) := by
  have hgain : 0 < S - K :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hind) (by linarith)
  apply (mul_le_mul_iff_left₀ hS).mp
  rcases le_total (B * (S - K)) (4 * K) with hl|hl
  · linear_combination K * hind + z * hl - (S - K) * hx + (S - K) * hy
  have hn := mul_le_mul_of_nonneg_right hz₁ (show 0 ≤ windowThreshold A B by
    unfold windowThreshold; positivity)
  have he : z * B * (B + 4) / 4 ≤ (1 - x) * K := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2 * B + 4 by positivity)).mp
    unfold windowThreshold at hn hscale
    linear_combination hn + hscale + hl + B * hx
  linear_combination (S - K) * he + (z * B / 4) * hl - (S - K) * hx + (S - K) * hy

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
