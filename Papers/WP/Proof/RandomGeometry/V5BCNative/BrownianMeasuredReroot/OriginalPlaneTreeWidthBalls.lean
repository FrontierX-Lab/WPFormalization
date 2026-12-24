import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallExchange
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallMinimum

/-! An oversized ball forces many marked centers. Exchange the center with
the lowest point and bound the resulting count by the low-label occupancy. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Mark

variable {m : ℕ} (hm : 0 < m)

def oversized (R u : ℕ) (q : PlaneLabelledTree m) : Prop :=
  ∃ (h : 0 < m) (x : PlaneTreePoint q), 4 * u ≤ ballCount h q x (scale m * (9 * R))

open _root_.Classical in
def oversizedSet (R u m : ℕ) : Finset (PlaneLabelledTree m) :=
  Finset.univ.filter (oversized R u)

theorem oversizes_iff {R u : ℕ} {q : PlaneLabelledTree m} :
    q ∈ oversizedSet R u m ↔ oversized R u q := by simp [oversizedSet]

private def score (u n : ℕ) : ℝ := if 4 * u ≤ n then 1 else 0

private theorem score_nonneg (u n : ℕ) : 0 ≤ score u n := by unfold score; split <;> norm_num

private theorem count_centers (q : PlaneLabelledTree m) (R u : ℕ) (h : oversized R u q) :
    (u : ℝ) ≤ ∑ i : Fin (m + 2),
      score u (ballCount hm q (pointIndexEquiv hm q i) (scale m * (18 * R))) := by
  obtain ⟨_, x, hx⟩ := h
  let S := ballSet hm q x (scale m * (9 * R))
  have hc (i : Fin (m + 2)) (hi : i ∈ S) :
      score u (ballCount hm q (pointIndexEquiv hm q i) (scale m * (18 * R))) = 1 := by
    unfold score
    refine ite_eq_left (hx.trans (Finset.card_le_card ?_))
    intro j hj
    have h₁ := (Finset.mem_filter.mp hi).2
    have h₂ := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine lt_of_le_of_lt (pointDist_triangle hm q _ x _) ?_
    rw [pointDist_comm hm q _ x]
    linarith only [h₁, h₂]
  refine le_trans (b := ∑ i ∈ S,
    score u (ballCount hm q (pointIndexEquiv hm q i) (scale m * (18 * R)))) ?_ ?_
  · rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (show u ≤ S.card from le_trans (by omega) hx)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => score_nonneg _ _)

private theorem count_low {R u : ℕ} (hR : 0 < R) (q : PlaneLabelledTree m) :
    score u (ballCount hm q none (scale m * (18 * R))) ≤
      if u ≤ occupancy (originalPlaneSpatialTree q) (20 * R) then 1 else 0 := by
  have hs : scale m * (18 * R) + 2 * scale m ≤ scale m * ↑(20 * R : ℕ) := by
    push_cast
    have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith [scale_pos m]
  have h := (ballCount_minimum hm q (scale m * (18 * R))).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (lowTime_le_count hm q hs)
      (by positivity)) _)
  have h' : (ballCount hm q none (scale m * (18 * R)) : ℝ) ≤
      1 + 2 * (occupancy (originalPlaneSpatialTree q) (20 * R) : ℝ) := by
    refine h.trans_eq ?_
    field_simp
  have hv : ballCount hm q none (scale m * (18 * R)) ≤
      1 + 2 * occupancy (originalPlaneSpatialTree q) (20 * R) := by exact_mod_cast h'
  unfold score
  split_ifs <;> norm_num
  omega

theorem oversized_bound {R : ℕ} (hR : 0 < R) (u : ℕ) (m : ℕ) :
    (u : ℝ) * (oversizedSet R u m).card ≤
      ((m + 2 : ℕ) : ℝ) * (highSet (20 * R) u m).card := by
  by_cases hm : 0 < m
  · let r := scale m * (18 * R)
    have hu : (∑ q : PlaneLabelledTree m, score u (ballCount hm q none r)) ≤
        ((highSet (20 * R) u m).card : ℝ) := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun q _ => count_low hm (u := u) hR q
      simpa only [highSet, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] using h
    refine le_trans (b := ∑ q : PlaneLabelledTree m, ∑ i : Fin (m + 2),
      score u (ballCount hm q (pointIndexEquiv hm q i) r)) ?_ ?_
    · have h := Finset.sum_le_sum (s := oversizedSet R u m) fun q hq =>
        count_centers hm q R u (oversizes_iff.mp hq)
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm] at h
      exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => Finset.sum_nonneg fun _ _ => score_nonneg _ _)
    · rw [ball_exchange]
      exact mul_le_mul_of_nonneg_left hu (by positivity)
  · have he : oversizedSet R u m = ∅ := by
      ext q
      simp [oversizedSet, oversized, hm]
    rw [he, Finset.card_empty, Nat.cast_zero, mul_zero]
    positivity

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
