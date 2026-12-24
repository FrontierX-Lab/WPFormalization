import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLowLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceInterpolation
import Batteries.Tactic.OpenPrivate

/-! Assign a contour slot to the child vertex of its tree edge. Each vertex
receives at most two slots, and only one contour step is needed. -/

noncomputable section
set_option autoImplicit false
open DyckStep
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open Mark

open private up_unique visit_mem from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstVertexClock
open private planeSpatialUnlabelledVisit_injective from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCornerPairing

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "T" => originalPlaneSpatialTree q
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "V" => planeSpatialUnlabelledVisit (T) 0
local notation "F" => planeSpatialOpposite (T) 0
local notation "Rank" => PlaneSpatialRank (T) 0

def pointDist (x y : PlaneTreePoint q) : ℝ :=
  scale m * (C).contour.successorGraph.dist x y

theorem pointDist_comm (x y : PlaneTreePoint q) : pointDist hm q x y = pointDist hm q y x := by
  rw [pointDist, pointDist, SimpleGraph.dist_comm]

theorem pointDist_triangle (x y z : PlaneTreePoint q) :
    pointDist hm q x z ≤ pointDist hm q x y + pointDist hm q y z := by
  unfold pointDist
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (scale_pos m).le
  rw [← Nat.cast_add, Nat.cast_le]
  exact (C).repointed_successorGraph_connected.dist_triangle

def slotChild (i : Rank) : PlaneTreePoint q × Bool :=
  if (V i).step = U then (some ((C).vertex (F i)), true) else (some ((C).vertex i), false)

private theorem up_injective {i j : Rank} (hi : (V i).step = U) (hj : (V j).step = U)
    (h : (C).vertex (F i) = (C).vertex (F j)) : i = j := by
  have he := congrArg (fun x => x.val.1) h
  change (V (F i)).source = (V (F j)).source at he
  rw [planeSpatialOpposite_visit, planeSpatialOpposite_visit] at he
  apply planeSpatialUnlabelledVisit_injective
  exact up_unique _ _ _ (visit_mem q i) (visit_mem q j) hi hj he

private theorem up_flip (i : Rank) (hi : (V i).step ≠ U) : (V (F i)).step = U := by
  rw [planeSpatialOpposite_visit, PlaneContourVisit.opposite]
  cases h : (V i).step with
  | U => exact (hi h).elim
  | D => rfl

theorem slotChild_injective : Function.Injective (slotChild hm q) := by
  intro i j h
  by_cases hi : (V i).step = U <;> by_cases hj : (V j).step = U <;>
    simp only [slotChild, hi, hj, ite_true, ite_false, Prod.mk.injEq, Option.some.injEq,
      Bool.true_eq_false, Bool.false_eq_true, and_false, and_true] at h
  · exact up_injective hm q hi hj h
  · apply (planeSpatialOpposite_involutive (T) 0).injective
    apply up_injective hm q (up_flip q _ hi) (up_flip q _ hj)
    rw [planeSpatialOpposite_involutive _ _ i, planeSpatialOpposite_involutive _ _ j]
    exact h

theorem slotChild_dist (i : Rank) :
    pointDist hm q (some ((C).vertex i)) (slotChild hm q i).1 ≤ 3 * scale m := by
  rw [slotChild]
  split
  · change pointDist hm q _ (some ((C).vertex (F i))) ≤ _
    have h : (C).vertex (F i) = (C).contour.corner (i.val + 1) :=
      (originalPlaneLabelledTreePairing hm q).start_at_reverse i
    rw [h, ← (C).contour_corner_fin]
    exact cornerDistance_step hm q i.val
  · change pointDist hm q _ (some ((C).vertex i)) ≤ _
    simp [pointDist, (scale_pos m).le]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
