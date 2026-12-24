import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSuccessorLeg
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLiftWalk

/-! A representative of the distinguished point is any minimum vertex.
This only increases distances by one. Every other vertex uses its actual
visits, and each actual directed successor edge has suitable representatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (e z : C(ℝ, ℝ))
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (C)
local notation "G" => CyclicLabelledContour.successorGraph (L)
local notation "P" => finiteCodeProjection 1 e z
local notation "Rank" =>
  Fin (List.length (originalPlaneSpatialContour (originalPlaneSpatialTree q) 0))

def represents (s : I) : PlaneTreePoint q → Prop
  | some x => vertex hm q s = x
  | none => (L).label (vertex hm q s) = (L).minimum

private theorem vertex_at (i : Rank) : ∃ s : I, vertex hm q s = (C).vertex i := by
  have hi : i.val ≤ 2 * m := by
    rw [← originalPlaneSpatialContour_duration q]
    exact i.isLt.le
  obtain ⟨s, hs⟩ := slot_exists hm i.val hi
  exact ⟨s, (congrArg (L).corner hs).trans ((C).contour_corner_fin i)⟩

theorem represents_exists (v : PlaneTreePoint q) : ∃ s : I, represents hm q s v := by
  cases v with
  | some v =>
    obtain ⟨i, rfl⟩ := (C).visits v
    exact vertex_at hm q i
  | none =>
    obtain ⟨x, hx⟩ := (L).minimum_attained
    obtain ⟨i, rfl⟩ := (C).visits x
    obtain ⟨s, hs⟩ := vertex_at hm q i
    exact ⟨s, (congrArg (L).label hs).trans hx⟩

theorem represents_dist (s : I) (v : PlaneTreePoint q) (h : represents hm q s v) :
    (G).dist (some (vertex hm q s)) v ≤ 1 := by
  cases v with
  | some x =>
    change vertex hm q s = x at h
    rw [h, SimpleGraph.dist_self]
    omega
  | none =>
    have he := (L).successorGraph_dist_point (vertex hm q s)
    change (L).label (vertex hm q s) = (L).minimum at h
    rw [h, sub_self, zero_add] at he
    exact (Nat.cast_le (α := ℤ)).mp (by rw [he, Nat.cast_one])

private theorem target_close (i : Rank) {r : ℝ} (hr : 0 < r) (he : legError hm q z < r) :
    ∃ s t : I, represents hm q s (some ((C).vertex i)) ∧ represents hm q t ((C).edgeTarget i) ∧
      dist ((P) s) ((P) t) < r := by
  have h := (C).targetRank_spec i
  cases hq : (C).targetRank i with
  | none =>
    rw [hq] at h
    change (L).label ((L).corner i.val) = (L).minimum at h
    rw [(C).contour_corner_fin] at h
    obtain ⟨s, hs⟩ := vertex_at hm q i
    refine ⟨s, s, hs, ?_, (dist_self _).trans_lt hr⟩
    rw [FiniteLabelledContour.edgeTarget, FiniteLabelledContour.target, hq]
    exact (congrArg (L).label hs).trans h
  | some j =>
    rw [hq] at h
    have h₀ := (C).targetRank_in_next_turn i hq
    have hi : i.val < 2 * m := by
      rw [← originalPlaneSpatialContour_duration q]
      exact i.isLt
    have hj : j < i.val + 2 * m := by
      rw [← originalPlaneSpatialContour_duration q]
      exact h₀.2
    obtain ⟨s, t, hs, ht, hd⟩ := successor_leg hm q e z hi hj h
    refine ⟨s, t, hs.trans ((C).contour_corner_fin i), ?_, hd.trans_lt he⟩
    rw [FiniteLabelledContour.edgeTarget, FiniteLabelledContour.target, hq]
    exact ht

theorem edge_close {r : ℝ} (hr : 0 < r) (he : legError hm q z < r)
    (x y : PlaneTreePoint q) (h : (G).Adj x y) :
    ∃ s t : I, represents hm q s x ∧ represents hm q t y ∧ dist ((P) s) ((P) t) < r := by
  obtain ⟨⟨i, b⟩, rfl, rfl⟩ := ((C).adjacent_iff_exists_dart _ _).mp h
  obtain ⟨s, t, hs, ht, hd⟩ := target_close hm q e z i hr he
  cases b with
  | false => exact ⟨s, t, hs, ht, hd⟩
  | true => exact ⟨t, s, ht, hs, (dist_comm _ _).trans_lt hd⟩

theorem same_close {r : ℝ} (he : legError hm q z < r)
    (htree : ∀ s t, vertex hm q s = vertex hm q t → dist ((P) s) ((P) t) < r)
    (s t : I) (x : PlaneTreePoint q) (hs : represents hm q s x) (ht : represents hm q t x) :
    dist ((P) s) ((P) t) < r := by
  cases x with
  | none => exact (minima_leg hm q e z s t hs ht).trans_lt he
  | some x =>
    change vertex hm q s = x at hs
    change vertex hm q t = x at ht
    exact htree s t (hs.trans ht.symm)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
