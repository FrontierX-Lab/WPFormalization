import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalEncounter

/-! A returning ray just outside a direct wall shadow ends between its ideal and fixed points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar

theorem left_bound {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : b * c = 1 + a * d) (h : c ≤ a)
    (H : encounter (a - d) (c - b) (a + d) (c + b)) :
    0 < a - d ∧ 2 * (a - c) < a - d ∧ 0 < 1 - (a - c) * (c - d) := by
  have h' : d < b := by nlinarith [mul_le_mul_of_nonneg_right h hd.le]
  obtain ⟨hi, hj⟩ := encounter_bounds H (by linarith) (by positivity) (by positivity)
  exact ⟨by linarith, by linarith, by nlinarith [mul_pos (sub_pos.mpr hj) hc]⟩

theorem encounter_left {a b c d u : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : b * c = 1 + a * d) (h : c ≤ a)
    (hu : 0 < u) (hu' : u ≤ 1) (ht : a - d = u + u⁻¹) :
    encounter (a - d) (c - b) (a + d) (c + b) ↔ a - c < u := by
  have hi : u ≤ u⁻¹ := hu'.trans (one_le_inv₀ hu |>.mpr hu')
  have hj : 1 - (a - c) * (c - d) = (u - (a - c)) * (u⁻¹ - (a - c)) := by
    linear_combination (c - a) * ht - mul_inv_cancel₀ hu.ne'
  constructor
  · intro H
    obtain ⟨_, hk, hl⟩ := left_bound ha hb hc hd he h H
    rw [hj] at hl
    exact sub_pos.mp (pos_of_mul_pos_left hl (by linarith))
  intro hu''
  have h' : d < b := by nlinarith [mul_le_mul_of_nonneg_right h hd.le]
  have hk : a + d < c + b := by
    have hh : 0 < 1 - (a - c) * (c - d) := hj.symm ▸
      mul_pos (sub_pos.mpr hu'') (sub_pos.mpr (hu''.trans_le hi))
    apply lt_of_mul_lt_mul_right _ hc.le
    nlinarith
  have hl : b < c := by
    have h₁ : d + u⁻¹ < c := by linarith
    have h₂ : 1 ≤ u⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ hu).mpr hu')
    have h₃ : d * u ≤ d * u⁻¹ := mul_le_mul_of_nonneg_left hi hd.le
    apply lt_of_mul_lt_mul_right _ hc.le
    nlinarith [congrArg (d * ·) ht, pow_lt_pow_left₀ h₁ (by positivity) (by decide : 2 ≠ 0)]
  obtain ⟨t, v, ht', hv, htv⟩ := solve_encounter (p := a - d) (r := c - b)
    (by linarith) (sub_pos.mpr hl) (by positivity) hk
    (by nlinarith [sq_le_sq₀ hc.le ha.le |>.mpr h, sq_lt_sq₀ hd.le hb.le |>.mpr h'])
  exact ⟨t, v, ht'.le, hv, htv⟩

end WP.Geometry.HyperbolicGaps.Normal
