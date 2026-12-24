import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeUniformRank

/-! Along converging triples, a vertex sampled at a rank with a nonzero
limiting time reads the corresponding distance from time zero. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open OddBridge

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (i : Fin (m + 2))
local notation "T" => pointIndexClock q i
local notation "D" => ((2 * m : ℕ) : ℝ)

def visitTime : I :=
  ⟨T / D, div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity : 0 < D)).mpr (Nat.cast_le.mpr (pointIndexClock_lt hm q i).le)⟩

theorem visitTime_slot : (slot m (visitTime hm q i)).val = T := by
  change ⌊D * ((T : ℝ) / D)⌋₊ = _
  rw [mul_div_cancel₀ _ (by positivity), Nat.floor_natCast]

theorem rank_read (hi : i ≠ 0) :
    scale m * (pointIndexDistance hm q i : ℝ) =
      distancePath hm q (0, visitTime hm q i) := by
  have h₀ : (slot m 0).val = 0 := by
    change ⌊D * 0⌋₊ = 0
    rw [mul_zero, Nat.floor_zero]
  have h₁ : D * (0 : I).val = ((slot m 0).val : ℝ) := by
    rw [h₀, Nat.cast_zero]
    exact mul_zero _
  have h₂ : D * (visitTime hm q i).val = ((slot m (visitTime hm q i)).val : ℝ) := by
    rw [visitTime_slot]
    exact mul_div_cancel₀ _ (by positivity)
  rw [distancePath_grid hm q _ _ h₁ h₂, slotDistance, h₀, visitTime_slot,
    pointIndexDistance_visit hm q i hi, Int.cast_natCast]
  let c := originalPlaneLabelledTreeContour hm q
  rw [show c.contour.corner 0 = _ from c.contour_corner_fin ⟨0, c.size_pos⟩]
  rfl

theorem visitTime_gap :
    dist (visitTime hm q i) (rankTime (m + 1) i) ≤
      2 * OddBridge.ratio m * (‖centeredShapePath q.1‖ + 3 * OddBridge.ratio m) +
        1 / ((m : ℝ) + 2) := by
  have h := pointIndexClock_error hm q i
  have h₀ := (abs_le.mp (height_floor_error q.1 (visitTime hm q i))).1
  rw [visitTime_slot] at h₀
  have h₁ := (le_abs_self ((centeredShapePath q.1) (visitTime hm q i))).trans
    (ContinuousMap.norm_coe_le_norm (centeredShapePath q.1) (visitTime hm q i))
  let H : ℝ := planeDyckPrefixHeight q.1.val (T)
  have h₂ : OddBridge.ratio m * H ≤ ‖centeredShapePath q.1‖ + 3 * OddBridge.ratio m := by
    unfold H
    linarith only [h₀, h₁]
  change |((T : ℝ) / D) - ((i.val : ℝ) / ((m + 1 + 1 : ℕ) : ℝ))| ≤ _
  rw [show D = 2 * (m : ℝ) by push_cast; rfl,
    show ((m + 1 + 1 : ℕ) : ℝ) = m + 2 by push_cast; ring]
  refine h.trans (add_le_add_left ?_ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num) (ratio_pos _).le))
  rw [show 2 * OddBridge.ratio m * (OddBridge.ratio m * H) =
      2 * H * OddBridge.ratio m ^ 2 by ring, ratio_sq, ← div_eq_mul_inv]
  change H / _ ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hH : 0 ≤ H := Nat.cast_nonneg _
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hm' hH, hH]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
