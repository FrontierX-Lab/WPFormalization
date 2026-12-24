import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextChildCriterion

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- The small and large score gains both propagate the scaled gap.
Here `B` is the increment of the quadratic weight `A`. -/
theorem pole_gap {z x y A B K S : ℝ} (hz : 0 < z) (hz₁ : z ≤ 1)
    (hA : 0 < A) (hB : 0 < B) (hS : 0 < S)
    (hscale : A + B ^ 2 / 4 ≤ K)
    (hx : S = z * A + (1 - x) * K) (hy : y * S = z * A)
    (hind : z * (B + 4) ≤ (1 - x) * (S - K)) (hx₁ : x < 1) :
    z * B ≤ (1 - y) * (S - K) := by
  have hK : 0 < K := by nlinarith [sq_nonneg B]
  have hgain : 0 < S - K :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hind) (by linarith)
  apply (mul_le_mul_iff_left₀ hS).mp
  rcases le_total (B * (S - K)) (4 * K) with hl|hl
  · linear_combination K * hind + z * hl - (S - K) * hx + (S - K) * hy
  have h₁ : 4 * A ≤ B * (S - K - z * B) := by
    linear_combination 4 * hscale + hl + B ^ 2 * hz₁
  have h₂ : B ^ 2 / 4 ≤ S - z * A := by
    linear_combination hscale + A * hz₁ + hgain.le
  have h₃ := mul_le_mul h₁ h₂ (by positivity)
    (by exact le_trans (by positivity) h₁)
  have h₄ : A * B ^ 2 ≤ B * ((S - K - z * B) * (S - z * A)) := by
    convert h₃ using 1 <;> ring
  have h₅ : A * B ≤ (S - K - z * B) * (S - z * A) := by
    apply (mul_le_mul_iff_right₀ hB).mp
    convert h₄ using 1
    ring
  have h₆ := mul_le_mul_of_nonneg_right (show z ^ 2 ≤ 1 by nlinarith) (mul_pos hA hB).le
  linear_combination h₅ + h₆ + (S - K) * hy


theorem pole_step {z y A B K S K' S' : ℝ} (hy₀ : 0 ≤ y) (hy₁ : y < 1)
    (hK : K' ≤ K) (hy : y * S = z * A)
    (hs : S' = z * (A + B) + (1 - y) * K')
    (h : z * B ≤ (1 - y) * (S - K)) :
    S' ≤ S ∧ z * B ≤ (1 - y) * (S' - K') := by
  constructor
  · linear_combination hs - hy + h + (1 - y) * hK
  · linear_combination -(1 - y) * hs + (1 - y) * hy + y * h + y * (1 - y) * hK

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
