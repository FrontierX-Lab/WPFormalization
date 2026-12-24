import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalSkew

/-! A nonprimitive motion has strictly smaller width than the primitive one at the same endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

open Real

private theorem log_strict {q u v a b : ℝ} (hq : 1 < q) (hu : 0 < u)
    (hv : 0 < v) (ha : 0 < a) (hb : 0 < b) (he : u * v < a * b) :
    log (1 + q * u * v) - log (1 + q⁻¹ * u * v) <
      log (1 + q * a * b) - log (1 + q⁻¹ * a * b) := by
  have hq' : 0 < q := zero_lt_one.trans hq
  have h : q⁻¹ < q := (inv_lt_one_of_one_lt₀ hq).trans hq
  rw [← log_div (by positivity) (by positivity), ← log_div (by positivity) (by positivity)]
  apply log_lt_log (by positivity)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr he)]

theorem width_strict {P : SL(2, ℝ)} (h : aligned P) {y z x : ℝ} (hy : 0 < y)
    (ha : neighbors (peripheral P y) x) (hb : neighbors (peripheral P z) x) (hyz : y < z) :
    rightTip (peripheral P z) x - leftTip (peripheral P z) <
      rightTip (peripheral P y) x - leftTip (peripheral P y) := by
  have ht := right_strict h hy ha hyz
  have hi : |tau (slide (peripheral P y) (-x))| < |tau (slide (peripheral P z) (-x))| := by
    rw [abs_of_neg (by linarith [ha.right] : tau (slide (peripheral P y) (-x)) < 0),
      abs_of_neg (by linarith [hb.right] : tau (slide (peripheral P z) (-x)) < 0)]
    exact neg_lt_neg ht
  have hl : 2 ≤ -tau (slide (peripheral P y) (-x)) := by linarith [ha.right]
  have hu := rate_anti (hl.trans (neg_le_abs _)) hi.le
  rw [leftTip, leftTip, half_gap hb (rate_pos _) hb.left_spec.2 (left_pos hb).1,
    half_gap ha (rate_pos _) ha.left_spec.2 (left_pos ha).1]
  exact log_strict (one_lt_exp_iff.mpr (by linarith [ha.length])) (rate_pos _) (rate_pos _)
    (rate_pos _) (rate_pos _) ((mul_lt_mul_of_pos_right (rate_lt hy hyz)
      (rate_pos _)).trans_le (mul_le_mul_of_nonneg_left hu (rate_pos _).le))

theorem no_hidden_power {P : SL(2, ℝ)} (h : aligned P) {y z x : ℝ} (hy : 0 < y)
    (ha : neighbors (peripheral P y) x) (hb : neighbors (peripheral P z) x) (hyz : y ≤ z)
    (he : rightTip (peripheral P y) x - leftTip (peripheral P y) ≤
      rightTip (peripheral P z) x - leftTip (peripheral P z)) :
    y = z := le_antisymm hyz (le_of_not_gt (fun hh => (width_strict h hy ha hb hh).not_ge he))

end WP.Geometry.HyperbolicGaps.Normal
