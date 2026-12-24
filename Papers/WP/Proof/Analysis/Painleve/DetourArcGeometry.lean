import Papers.WP.Proof.Analysis.Painleve.DetourAngles

noncomputable section
open Complex Set
namespace WP.Analysis.HuYanDetour

theorem norm_sub_real_sq (z : ℂ) (a : ℝ) :
    ‖z - (a : ℂ)‖ ^ 2 = (z.re - a) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two]

theorem norm_sub_real_le_of_midpoint {z : ℂ} {a b : ℝ}
    (hab : a ≤ b) (hz : (a + b) / 2 ≤ z.re) :
    ‖z - (b : ℂ)‖ ≤ ‖z - (a : ℂ)‖ := by
  have h := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 2 * z.re - (a + b) by linarith)
  have ha := norm_sub_real_sq z a
  have hb := norm_sub_real_sq z b
  nlinarith [norm_nonneg (z - (a : ℂ)), norm_nonneg (z - (b : ℂ))]

theorem norm_sub_real_le_of_midpoint_left {z : ℂ} {a b : ℝ}
    (hab : a ≤ b) (hz : z.re ≤ (a + b) / 2) :
    ‖z - (a : ℂ)‖ ≤ ‖z - (b : ℂ)‖ := by
  have h := mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ a + b - 2 * z.re by linarith)
  have ha := norm_sub_real_sq z a
  have hb := norm_sub_real_sq z b
  nlinarith [norm_nonneg (z - (a : ℂ)), norm_nonneg (z - (b : ℂ))]

def outerArc (c r previousGap nextGap : ℝ) : Piece :=
  .arc c r (Real.pi - cutAngle r previousGap) (cutAngle r nextGap)

theorem outerArc_angle_bounds {r dp dn t : ℝ} (hr : 0 < r)
    (hp : 0 ≤ dp) (hn : 0 ≤ dn) (ht : t ∈ Icc (0 : ℝ) 1) :
    let a := Real.pi - cutAngle r dp
    let b := cutAngle r dn
    b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ a := by
  have hp0 := cutAngle_nonneg r dp
  have hn0 := cutAngle_nonneg r dn
  have hp1 := cutAngle_le_half_pi hr hp
  have hn1 := cutAngle_le_half_pi hr hn
  have hba : cutAngle r dn ≤ Real.pi - cutAngle r dp := by linarith
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hba)]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hba)]

theorem outerArc_cost_le {c r dp dn : ℝ} (hr : 0 < r)
    (hp : 0 ≤ dp) (hn : 0 ≤ dn) :
    (outerArc c r dp dn).cost ≤ Real.pi * r := by
  have hp0 := cutAngle_nonneg r dp
  have hn0 := cutAngle_nonneg r dn
  have hp1 := cutAngle_le_half_pi hr hp
  have hn1 := cutAngle_le_half_pi hr hn
  change |r| * |cutAngle r dn - (Real.pi - cutAngle r dp)| ≤ _
  rw [abs_of_pos hr, abs_of_nonpos (by linarith)]
  nlinarith

theorem outerArc_norm {c r dp dn t : ℝ} (hr : 0 < r) :
    ‖(outerArc c r dp dn).eval t - (c : ℂ)‖ = r := by
  change ‖circleMap c r _ - (c : ℂ)‖ = r
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]

theorem outerArc_real_bounds {c r dp dn t : ℝ} (hr : 0 < r)
    (hp : 0 ≤ dp) (hn : 0 ≤ dn) (ht : t ∈ Icc (0 : ℝ) 1) :
    c - min r (dp / 2) ≤ ((outerArc c r dp dn).eval t).re ∧
    ((outerArc c r dp dn).eval t).re ≤ c + min r (dn / 2) := by
  let a := Real.pi - cutAngle r dp
  let b := cutAngle r dn
  let θ := a + t * (b - a)
  have hb0 : 0 ≤ b := cutAngle_nonneg r dn
  have haπ : a ≤ Real.pi := by dsimp [a]; linarith [cutAngle_nonneg r dp]
  have hθ := outerArc_angle_bounds hr hp hn ht
  change b ≤ θ ∧ θ ≤ a at hθ
  have hθ0 : 0 ≤ θ := hb0.trans hθ.1
  have hθπ : θ ≤ Real.pi := hθ.2.trans haπ
  have hleft := mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hθ0 haπ hθ.2) hr.le
  have hright := mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi hb0 hθπ hθ.1) hr.le
  have hval : ((outerArc c r dp dn).eval t).re = c + r * Real.cos θ := by
    change (circleMap c r θ).re = _
    have heq : circleMap (c : ℂ) r θ = (c : ℂ) + circleMap 0 r θ := by simp [circleMap]
    rw [heq, Complex.add_re, Complex.ofReal_re, circleMap_zero_re]
  rw [hval]
  change r * Real.cos (Real.pi - cutAngle r dp) ≤ r * Real.cos θ at hleft
  change r * Real.cos θ ≤ r * Real.cos (cutAngle r dn) at hright
  rw [Real.cos_pi_sub, mul_neg, radius_cos_cutAngle hr hp] at hleft
  rw [radius_cos_cutAngle hr hn] at hright
  constructor <;> linarith


theorem outerArc_away_left {a c r dp dn t : ℝ} (hr : 0 < r)
    (hp : 0 ≤ dp) (hn : 0 ≤ dn) (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : a ≤ c - dp) : r ≤ ‖(outerArc c r dp dn).eval t - (a : ℂ)‖ := by
  have hstrip := (outerArc_real_bounds (c := c) hr hp hn ht).1
  have hmid : (a + c) / 2 ≤ ((outerArc c r dp dn).eval t).re := by
    linarith [min_le_right r (dp / 2)]
  calc
    r = ‖(outerArc c r dp dn).eval t - (c : ℂ)‖ := (outerArc_norm hr).symm
    _ ≤ _ := norm_sub_real_le_of_midpoint (by linarith) hmid

theorem outerArc_away_right {b c r dp dn t : ℝ} (hr : 0 < r)
    (hp : 0 ≤ dp) (hn : 0 ≤ dn) (ht : t ∈ Icc (0 : ℝ) 1)
    (hb : c + dn ≤ b) : r ≤ ‖(outerArc c r dp dn).eval t - (b : ℂ)‖ := by
  have hstrip := (outerArc_real_bounds (c := c) hr hp hn ht).2
  have hmid : ((outerArc c r dp dn).eval t).re ≤ (c + b) / 2 := by
    linarith [min_le_right r (dn / 2)]
  calc
    r = ‖(outerArc c r dp dn).eval t - (c : ℂ)‖ := (outerArc_norm hr).symm
    _ ≤ _ := norm_sub_real_le_of_midpoint_left (by linarith) hmid

end WP.Analysis.HuYanDetour
