import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisibleSlots
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCrossingBall

/-! A crossing between the two low cuts bounds the full visible count by
the number of actual graph vertices in a ball, including the closing corner. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark Visibility

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "T" => originalPlaneSpatialTree q
local notation "L" => FiniteLabelledContour.contour (originalPlaneLabelledTreeContour hm q)

theorem visible_count_le (H R high : ℤ) :
    visible H R (T) (-high) ≤
      Nat.card (VisibleSet (L) (2 * m) 0 (2 * m) high (high + R)) := by
  obtain ⟨S, hS, hs⟩ := traces H R (T) 0 high
  rw [zero_sub] at hS
  let U := VisibleSet (L) (2 * m) 0 (2 * m) high (high + R)
  have he (v : S) : ∃ a : U, a.val.val = v.val := by
    obtain ⟨a, ha, h⟩ := trace_visible hm q (hs v.val v.property)
    exact ⟨⟨a, ha⟩, h⟩
  choose f hf using he
  have fi : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    rw [← hf v, ← hf w, h]
  rw [← hS]
  change S.card ≤ Nat.card U
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Nat.card_le_card_of_injective f fi

theorem crossing_bounds_visible {N : ℕ} {low high r : ℤ} {s t : ℕ → ℕ}
    (H R : ℤ) (h : CrossingBetweenCuts (L) (2 * m) N low high s t)
    (hr : (N : ℤ) + (high + R) + high - 2 * low + 2 < r) :
    visible H R (T) (-high) ≤
      ballCount hm q (some ((L).corner (s 0))) (scale m * r) :=
  (visible_count_le hm q H R high).trans (visible_cut_ballCount hm q h hr)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
