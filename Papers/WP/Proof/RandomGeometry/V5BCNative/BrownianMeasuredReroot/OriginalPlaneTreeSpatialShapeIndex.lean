import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeHeightReturns
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCornerPairing

/-! Forgetting the marks on the original plane shape preserves the
actual ordered visits and the exact pairing of opposite corners. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

variable {m : ℕ} (q : PlaneLabelledTree m)

local notation "t" => originalPlaneSpatialTree q
local notation "l" => originalPlaneSpatialContour (originalPlaneSpatialTree q) 0
local notation "f" => DyckWord.toTree (Subtype.val (Prod.fst q))
local notation "L" => planeContour (DyckWord.toTree (Subtype.val (Prod.fst q)))

private theorem spatialShape_forget : (l).map SpatialPlaneContourVisit.visit = L := by
  rw [originalPlaneSpatialContour_forget,originalPlaneSpatialTree_forget]

/-- The actual labelled and unlabelled contours have the same original
rank at every visit. -/
def originalPlaneSpatialShapeIndex : PlaneSpatialRank t 0 ≃ Fin (L).length :=
  finCongr (by simpa only [List.length_map] using congrArg List.length (spatialShape_forget q))

theorem originalPlaneSpatialShapeIndex_get (i : PlaneSpatialRank t 0) :
    (L).get (originalPlaneSpatialShapeIndex q i) = planeSpatialUnlabelledVisit t 0 i := by
  have hi : i.val < ((l).map SpatialPlaneContourVisit.visit).length := by
    simpa only [List.length_map] using i.isLt
  have h := List.getElem_of_eq (spatialShape_forget q) hi
  have hRank : (originalPlaneSpatialShapeIndex q i).val = i.val := rfl
  simpa only [List.getElem_map,List.get_eq_getElem,planeSpatialUnlabelledVisit,hRank] using h.symm

/-- Forgetting marks commutes with the literal reversal of the same
original contour edge. -/
theorem originalPlaneSpatialShapeIndex_opposite (i : PlaneSpatialRank t 0) :
    originalPlaneSpatialShapeIndex q (planeSpatialOpposite t 0 i) =
      planeContourOppositePerm (f) (originalPlaneSpatialShapeIndex q i) := by
  apply (planeContour_nodup (f)).injective_get
  rw [originalPlaneSpatialShapeIndex_get,planeContourOppositePerm_get,
    originalPlaneSpatialShapeIndex_get,planeSpatialOpposite_visit]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

