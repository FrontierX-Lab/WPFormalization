import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextRatio

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

/-- The exact factorial weight in the ratio of two adjacent mixed intersections. -/
def ratioWeight (b : ℝ) (m : ℕ) := ((m : ℝ) + 1) * (b - 2 * m)

/-- Sufficient local conditions on the first differences, before partial summation. -/
structure DifferenceBounds (b : ℝ) (d : ℕ) (D : ℕ → ℝ) : Prop where
  pos : ∀ m ≤ d, 0 < D m
  mono : ∀ m < d, (if m = 0 then 0 else D (m-1) / D m) ≤ D m / D (m+1)
  step : ∀ m < d, 0 < b - 4 * ((m : ℝ) + 1) →
    b * (D m / D (m+1) - if m = 0 then 0 else D (m-1) / D m) ≤ 4
  scale : ∀ m, m + 1 < d →
    ratioWeight b (m+1) * D (m+2) / D (m+1) ≤ ratioWeight b m * D (m+1) / D m

theorem score_step {a c y B C K L u v w t : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) (hs : v = u + t)
    (hf : c - a = B) (hy : (1 - y) * v = t)
    (hL : L * t = c * (w - v))
    (hC : B / (1 - y) ≤ C) (hK : L ≤ K)
    (h : (C + K) * u ≤ a * v) :
    (B / (1 - y) + L) * v ≤ c * w ∧ c * u * w ≤ a * v ^ 2 := by
  have hd : 0 < 1 - y := pos_of_mul_pos_left (hy.symm ▸ ht) hv.le
  have ht' : B / (1 - y) * t = B * v := by
    rw [← hy,← mul_assoc, div_mul_cancel₀ B hd.ne']
  have h₁ : (B / (1 - y) + L) * u ≤ a * v :=
    (mul_le_mul_of_nonneg_right (add_le_add hC hK) hu.le).trans h
  have he : c * w = a * v + (B / (1 - y) + L) * t := by
    linear_combination v * hf - ht' - hL
  constructor
  · rw [he,hs, mul_add]
    rw [hs] at h₁
    exact add_le_add_left h₁ _
  · rw [mul_comm c, mul_assoc, he, mul_add]
    have hz := mul_le_mul_of_nonneg_right h₁ ht.le
    linear_combination hz - a * v * hs

theorem ratio_identity {u v s t x y f : ℝ} (hu : 0 < u)
    (hs : v = u + t) (hx : (1 - x) * u = s)
    (hy : (1 - y) * v = t) (hf : f * t = s) :
    y * (1 - x + f) = f := by
  have he : (1 - y) * u = y * t := by linear_combination hy - (1 - y) * hs
  apply mul_right_cancel₀ (show u ≠ 0 from hu.ne')
  linear_combination y * hx - y * hf - f * he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
