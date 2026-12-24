import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPhysicalBounds

/-! The limiting integral on the positive length domain is the signed interval kernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

theorem ray_clip (q : ℝ) (hq : 0 ≤ q) (f b : ℝ → ℝ)
    (h : ∀ t, 0 < t → t ≤ q → f t = b t)
    (hz : ∀ t, q < t → f t = 0) :
    (∫ t, f t ∂ray) = ∫ t in 0..q, b t := by
  calc
    _ = ∫ t, (Set.Ioc 0 q).indicator b t ∂ray := by
      refine integral_congr_ae ?_
      filter_upwards [ray_pos] with t ht
      rcases le_or_gt t q with he|he
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 q from ⟨ht, he⟩)]
        exact h t ht he
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 q from fun hp => he.not_ge hp.2)]
        exact hz t he
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hq]
      unfold ray
      rw [Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left (show Set.Ioc 0 q ⊆ Set.Ioi 0 from fun _ ht => ht.1)]

theorem tent_zero (q t : ℝ) (hq : 0 ≤ q) (ht : q ≤ t) : tent q t = 0 := by
  rw [tent, max_eq_right (by linarith : q - t ≤ 0),
    max_eq_right (by linarith : -q - t ≤ 0), sub_zero]

theorem tent_gap_nonneg (q : ℝ) (hq : 0 ≤ q) (f : ℝ → ℝ) :
    (∫ t, tent q t * f t ∂ray) = gap q f := by
  refine ray_clip q hq _ _ (fun t hp ht => ?_) (fun t ht => ?_)
  · rw [tent, max_eq_left (sub_nonneg.mpr ht), max_eq_right (by linarith : -q - t ≤ 0),
      sub_zero, mul_comm]
  · rw [tent_zero q t hq ht.le, zero_mul]

theorem gap_neg (q : ℝ) (f : ℝ → ℝ) (hf : ∀ t, f (-t) = -f t) :
    gap (-q) f = -gap q f := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := q) (fun t => f t * (-q - t))
  simp only [hf, neg_zero, show ∀ t : ℝ, -q - -t = -(q - t) from fun _ => by ring,
    neg_mul_neg] at h
  rw [gap, intervalIntegral.integral_symm, ← h]
  rfl

theorem tent_gap (q : ℝ) (f : ℝ → ℝ) (hf : ∀ t, f (-t) = -f t) :
    (∫ t, tent q t * f t ∂ray) = gap q f := by
  rcases le_total 0 q with h|h
  · exact tent_gap_nonneg q h _
  have H := tent_gap_nonneg (-q) (by linarith) f
  have he (t : ℝ) : tent (-q) t = -tent q t := by simp [tent]
  simp only [he, neg_mul, integral_neg, gap_neg q f hf, neg_inj] at H
  exact H

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
