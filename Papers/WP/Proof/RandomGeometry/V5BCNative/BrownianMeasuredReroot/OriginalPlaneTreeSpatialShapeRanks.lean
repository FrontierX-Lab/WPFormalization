import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpatialShapeIndex
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedShapePairing
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedMarkedTree

/-! Reading the original labelled contour preserves the exact ranks
and opposite visits of the recovered ordered shape. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open PublishedQuadrangulation

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)

local notation "DD" => RepointedDescendingDart c r
local notation "Tree" => c.repointedPlaneLabelledTree p r m hN hV root hRoot
local notation "Index" => c.repointedContourIndex p r m hN hV root hRoot
local notation "Opp" => c.repointedContourOpposite p r m hN hV root hRoot

/-- Rank transport from the genuine labelled forward contour to the
actual red darts of the reconstructed tree. -/
def repointedMarkedTree_visitIndex (start : DD) :
    PlaneSpatialRank (originalPlaneSpatialTree (Tree start)) 0 ≃ Fin n :=
  finCongr ((originalPlaneSpatialContour_duration (Tree start)).trans hN.symm)

local notation "J" => c.repointedMarkedTree_visitIndex p r m hN hV root hRoot

theorem repointedMarkedTree_visitIndex_opposite (start : DD)
    (i : PlaneSpatialRank (originalPlaneSpatialTree (Tree start)) 0) :
    J start (planeSpatialOpposite (originalPlaneSpatialTree (Tree start)) 0 i) =
      Opp start (J start i) := by
  let q := Tree start
  let E : Fin n ≃ Fin (planeContour q.1.val.toTree).length :=
    c.repointedPlaneShape_visitIndex p r m hN hV root hRoot start
  let t := originalPlaneSpatialTree q
  let flip := planeContourOppositePerm q.1.val.toTree
  have compat (j : PlaneSpatialRank t 0) : E (J start j) = originalPlaneSpatialShapeIndex q j := Fin.ext rfl
  have h := c.repointedContourOpposite_eq_shape p r m hN hV root hRoot start
  change Opp start = E.trans (flip.trans E.symm) at h
  have hRank := congrArg (fun g : Equiv.Perm (Fin n) => g (J start i)) h
  change Opp start (J start i) = E.symm (flip (E (J start i))) at hRank
  apply E.injective
  calc
    E (J start (planeSpatialOpposite t 0 i)) =
      originalPlaneSpatialShapeIndex q (planeSpatialOpposite t 0 i) := compat _
    _ = flip (originalPlaneSpatialShapeIndex q i) := originalPlaneSpatialShapeIndex_opposite q i
    _ = flip (E (J start i)) := congrArg flip (compat i).symm
    _ = E (E.symm (flip (E (J start i)))) := (E.apply_symm_apply _).symm
    _ = E (Opp start (J start i)) := congrArg E hRank.symm

/-- Opposite rank in the original labelled traversal means exactly
reversal of the same actual recovered red edge. -/
theorem repointedMarkedTree_index_opposite_dart (start : DD)
    (i : PlaneSpatialRank (originalPlaneSpatialTree (Tree start)) 0) :
    Index start (J start (planeSpatialOpposite (originalPlaneSpatialTree (Tree start)) 0 i)) =
      c.repointedDiagonalFlip p r (Index start (J start i)) := by
  rw [c.repointedMarkedTree_visitIndex_opposite p r m hN hV root hRoot start i]
  exact (Index start).apply_symm_apply _

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
