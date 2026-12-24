import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcCost

/-! Distances of arbitrary representatives are controlled by the
graph length with at most one extra edge at each of the endpoints. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

variable {m N : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (e z : C(ℝ, ℝ))
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (C)
local notation "G" => CyclicLabelledContour.successorGraph (L)
local notation "P" => finiteCodeProjection 1 e z
local notation "Z" => planeLabelPath hm (scale m) q
local notation "err" => dist (Z) (originalNormalizedRadialUnitPath z) + scale m

theorem graph_segment (γ : ℕ → PlaneTreePoint q)
    (h : ∀ i < N, (G).Adj (γ i) (γ (i + 1))) :
    (G).dist (γ 0) (γ N) ≤ N := by
  induction N with
  | zero => exact SimpleGraph.dist_self.le
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := SimpleGraph.dist_eq_one_iff_adj.mpr (h n (by omega))
    exact (C).repointed_successorGraph_connected.dist_triangle.trans
      (Nat.add_le_add h₁ h₂.le)

theorem represents_near (s t : I) (v w : PlaneTreePoint q)
    (hs : represents hm q s v) (ht : represents hm q t w) (h : (G).dist v w ≤ N) :
    slotDistance hm q s t ≤ scale m * (N + 2 : ℕ) := by
  have hc := (C).repointed_successorGraph_connected
  have hs' := represents_dist hm q s v hs
  have ht' := represents_dist hm q t w ht
  rw [SimpleGraph.dist_comm] at ht'
  have hv : (G).dist (some (vertex hm q s)) w ≤ 1 + N :=
    hc.dist_triangle.trans (Nat.add_le_add hs' h)
  apply mul_le_mul_of_nonneg_left _ (scale_pos _).le
  apply Nat.cast_le.mpr
  exact hc.dist_triangle.trans ((Nat.add_le_add hv ht').trans_eq (by omega))

def arcControl (d : ℕ) (ε : ℝ) : Prop :=
  (∀ s t : I, slotDistance hm q s t ≤ scale m * (3 * d + 2 : ℕ) →
    dist ((P) s) ((P) t) ≤ ε) ∧ 2 * scale m * d + 4 * (err) ≤ ε

theorem arcControl.short {d : ℕ} {ε : ℝ} (h : arcControl hm q e z d ε)
    {s t : I} {v w : PlaneTreePoint q} (hs : represents hm q s v)
    (ht : represents hm q t w) (hv : (G).dist v w ≤ 3 * d) : dist ((P) s) ((P) t) ≤ ε :=
  h.1 s t (represents_near hm q s t v w hs ht hv)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
