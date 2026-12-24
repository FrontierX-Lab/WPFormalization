import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalContourOptionalMarks
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedMarkedTree
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReadoutInjective

/-! The original spatial contour recovers the signed increment at
each actual upward visit of the reconstructed marked red tree. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm DyckStep PublishedQuadrangulation

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)

local notation "DD" => RepointedDescendingDart c r
local notation "Tree" => c.repointedPlaneLabelledTree p r m hN hV root hRoot

private def signedMark (a : Fin 3) : ℤ := (a.val : ℤ) - 1

/-- The first-visit increments occur at precisely the same ranks
when the recovered marked tree is read using the original contour. -/
theorem repointedPlaneLabelledTree_upLabels (start : DD) :
    (originalPlaneSpatialContour (originalPlaneSpatialTree (Tree start)) 0).map originalPlaneUpIncrement =
      (List.range n).map (fun i => (c.repointedEdgeUpMark p r root start i).map signedMark) := by
  let q := Tree start
  let l := originalPlaneSpatialContour (originalPlaneSpatialTree q) 0
  let mark := c.repointedEdgeUpMark p r root start
  let isUp : DyckStep → Bool := fun s => decide (s = U)
  let w := q.1.val
  have hWord : (List.range n).map (c.repointedContourDyckStep p r root start) = w.toList := rfl
  change l.map originalPlaneUpIncrement = (List.range n).map (fun i => (mark i).map signedMark)
  apply optionalMarkLists_eq
  · calc
      _ = (l.map (fun e => e.visit.step)).map isUp := by
        simp only [List.map_map]
        congr 1
        funext e
        change (originalPlaneUpIncrement e).isSome = decide (e.visit.step = U)
        unfold originalPlaneUpIncrement
        cases e.visit.step <;> simp
      _ = w.toList.map isUp := by rw [originalPlaneSpatialContour_shape_readout q]
      _ = _ := by
        rw [←hWord]
        simp only [List.map_map]
        congr 1
        funext i
        unfold Function.comp isUp mark repointedEdgeUpMark
        by_cases h : c.repointedContourDyckStep p r root start i = U <;> simp [h]
  · calc
      _ = (List.ofFn q.2).map signedMark := by
        simp only [List.filterMap_map,Function.id_comp]
        rw [originalPlaneSpatialContour_mark_readout q]
        exact List.ofFn_comp' q.2 signedMark
      _ = ((List.range n).filterMap mark).map signedMark := by
        rw [c.repointedPlaneLabelledTree_markOrder p r m hN hV root hRoot start]
      _ = _ := by simp only [List.map_filterMap,List.filterMap_map,Function.id_comp]

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
