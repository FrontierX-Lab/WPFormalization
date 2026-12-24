import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityFlux

/-! Bounds at the primary scale s and the secondary scale s². -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.MeasuredCut

open Physical Physical.Weak

theorem second_scale_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ x : ℝ,
      ‖iteratedDeriv 2 (rise (s ^ 2)) x‖ * s ^ 4 ≤ C := by
  obtain ⟨A,hA,h⟩ := order_rise_cost 2
  refine ⟨4 * A, by positivity, ?_⟩
  intro s hs x
  by_cases hx : x ∈ Set.Ioo (s ^ 2 / 2) (3 * s ^ 2)
  · have hp : 0 < x := (half_pos (sq_pos_of_pos hs)).trans hx.1
    have hu : s ^ 4 ≤ 4 * x ^ 2 := by
      have hx' : s ^ 2 ≤ 2 * x := by linarith [hx.1]
      calc
        _ = (s ^ 2) ^ 2 := by ring
        _ ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hx' 2
        _ = _ := by ring
    calc
      _ ≤ ‖iteratedDeriv 2 (rise (s ^ 2)) x‖ * (4 * x ^ 2) :=
        mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ = 4 * (‖iteratedDeriv 2 (rise (s ^ 2)) x‖ * x ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h _ x (sq_pos_of_pos hs) hx) (by norm_num)
  have he : iteratedDeriv 2 (rise (s ^ 2)) x = 0 := order_rise_off (sq_pos_of_pos hs) hx 1
  rw [he, norm_zero, zero_mul]
  positivity

theorem seventh_band_bound {s m d e c A b : ℝ}
    (hs : 0 < s) (hm : 0 < m) (hl : m ≤ 3 * s)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hdm : d * m ^ 2 ≤ A) (he : e ≤ m ^ (5 + 2) * b) :
    c * d * e ≤ s ^ 5 * ((3 ^ 5 * (c * A)) * b) := by
  have hA := (mul_nonneg hd (sq_nonneg m)).trans hdm
  calc
    _ ≤ c * d * (m ^ (5 + 2) * b) := mul_le_mul_of_nonneg_left he (mul_nonneg hc hd)
    _ = m ^ 5 * (c * (d * m ^ 2) * b) := by ring
    _ ≤ (3 * s) ^ 5 * (c * A * b) := by gcongr
    _ = _ := by ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.MeasuredCut
