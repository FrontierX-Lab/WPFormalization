import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistGapPower

/-! Uniform arbitrary-order decay for the squared error in the waist period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Metric
open scoped Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path

theorem waist_error_rate (N : ℕ) {η κ r C B σ : ℝ}
    (hη : 0 < η) (hκ : 0 < κ) (hr : 0 < r) (hC : 0 < C) (hB : 0 ≤ B) (hσ : 0 < σ) :
    ∃ d δ A : ℝ, 0 < d ∧ 0 < δ ∧ 0 < A ∧
      (2 * ((N + 1 : ℕ) : ℝ) + 1) * d ≤ η / 4 / 2 ∧ δ ≤ d ∧
      ∀ (L D : ℝ) (e : ℂ), 0 < L → L < δ → 0 ≤ D →
        D / 2 * Real.exp (8 * κ / L) < 2 * r → ‖e‖ ≤ B * D →
        let E := 16 * C * π ^ 2 * (L / d) ^ (N + 1)
        E ≤ 1 ∧ L ^ 3 * (E + ‖e‖) ^ 2 * (2 * σ)⁻¹ ≤ A * L ^ N := by
  let n := N + 1
  let d := (η / 4 / 2) / (2 * (n : ℝ) + 1)
  let W := 16 * C * π ^ 2
  have hd : 0 < d := by unfold d; positivity
  have hW : 0 < W := by unfold W; positivity
  let δ := min d (min 1 (d / W))
  have hδ : 0 < δ := by unfold δ; positivity
  let M := W / d ^ n + B * (4 * r * n.factorial / (8 * κ) ^ n)
  have hM : 0 < M := by unfold M; positivity
  let A := M ^ 2 * (2 * σ)⁻¹
  have hA : 0 < A := by unfold A; positivity
  have hδd : δ ≤ d := min_le_left ..
  refine ⟨d,δ,A,hd,hδ,hA,?_,hδd,?_⟩
  · exact ((le_div_iff₀' (by positivity : 0 < 2 * (n : ℝ) + 1)).mp
      (show d ≤ (η / 4 / 2) / (2 * (n : ℝ) + 1) from le_rfl))
  intro L D e hL hs hn he hb E
  have hs' : L < min 1 (d / W) := hs.trans_le (min_le_right ..)
  have hsmall := (lt_min_iff.mp hs').1.le
  have hld : L / d ≤ 1 := (div_le_one hd).mpr (hs.le.trans hδd)
  have hu : E + ‖e‖ ≤ M * L ^ n :=
    waist_combined_power n hκ hL hn he hB hb
  constructor
  · have hw : W * L ≤ d := (le_div_iff₀' hW).mp (lt_min_iff.mp hs').2.le
    calc
      E ≤ W * (L / d) := mul_le_mul_of_nonneg_left
        (pow_le_of_le_one (by positivity) hld (Nat.succ_ne_zero N)) hW.le
      _ ≤ 1 := by rw [← mul_div_assoc]; exact (div_le_one hd).mpr hw
  have hE : 0 ≤ E := by unfold E; positivity
  calc
    _ ≤ L ^ 3 * (M * L ^ n) ^ 2 * (2 * σ)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)) (by positivity)
    _ = A * L ^ (3 + n * 2) := by
      rw [pow_add L 3 (n * 2),pow_mul L n 2,mul_pow]
      unfold A
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hL.le hsmall (show N ≤ 3 + n * 2 by unfold n; omega)) hA.le

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path
