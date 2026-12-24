import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSpatialShapeRanks
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedUpLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeNumericReadout

/-! The recovered marked tree's original traversal reads the same
actual distance labels at every red dart. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm DyckStep PublishedQuadrangulation

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)
  (start : RepointedDescendingDart c r)

private abbrev recoveredLabelTree : BinaryTree (Fin 3) :=
  originalPlaneSpatialTree (c.repointedPlaneLabelledTree p r m hN hV root hRoot start)

private abbrev RecoveredLabelRank := PlaneSpatialRank (recoveredLabelTree c p r m hN hV root hRoot start) 0

/-- The visit of the original marked-tree traversal at its actual
recovered contour rank. -/
def repointedMarkedTree_spatialVisit (i : RecoveredLabelRank c p r m hN hV root hRoot start) :
    SpatialPlaneContourVisit :=
  (originalPlaneSpatialContour (recoveredLabelTree c p r m hN hV root hRoot start) 0).get i

private def oldLabelDartAt (k : ℕ) : RepointedDescendingDart c r :=
  ((c.repointedContourCycle p r)^k) start

/-- The shifted original graph-distance label of the physical red
contour's source at the specified rank. -/
def repointedContourOldLabel (k : ℕ) : ℤ :=
  c.repointedTreeLabel r start (c.repointedOldVertex r (oldLabelDartAt c p r start k))

/-- The shifted original graph-distance label at the physical red
contour's target, using the genuine diagonal flip. -/
def repointedContourOldTargetLabel (k : ℕ) : ℤ :=
  c.repointedTreeLabel r start
    (c.repointedOldVertex r ((c.repointedDiagonalFlip p r) (oldLabelDartAt c p r start k)))

set_option maxHeartbeats 2500000 in
private theorem forward_up_increment (i : RecoveredLabelRank c p r m hN hV root hRoot start)
    (hu : (c.repointedMarkedTree_spatialVisit p r m hN hV root hRoot start i).visit.step = U) :
    (c.repointedMarkedTree_spatialVisit p r m hN hV root hRoot start i).targetLabel -
      (c.repointedMarkedTree_spatialVisit p r m hN hV root hRoot start i).sourceLabel =
      c.repointedContourOldTargetLabel p r start i.val - c.repointedContourOldLabel p r start i.val := by
  let t := recoveredLabelTree c p r m hN hV root hRoot start
  let visits := originalPlaneSpatialContour t 0
  let decode : Fin 3 → ℤ := fun a => (a.val : ℤ) - 1
  let mark := c.repointedEdgeUpMark p r root start
  have hList := c.repointedPlaneLabelledTree_upLabels p r m hN hV root hRoot start
  change visits.map originalPlaneUpIncrement = (List.range n).map (fun k => (mark k).map decode) at hList
  have hi : i.val < (visits.map originalPlaneUpIncrement).length := by
    simpa only [List.length_map] using i.isLt
  have hMark : originalPlaneUpIncrement (c.repointedMarkedTree_spatialVisit p r m hN hV root hRoot start i) =
      (mark i.val).map decode := by
    change originalPlaneUpIncrement (visits.get i) = _
    have hElem := List.getElem_of_eq hList hi
    simpa only [List.getElem_map,List.getElem_range,List.get_eq_getElem] using hElem
  rw [originalPlaneUpIncrement,hu] at hMark
  by_cases hUp : c.repointedContourDyckStep p r root start i.val = U
  · simp only [mark,repointedEdgeUpMark,ite_eq_left hUp,Option.map_some] at hMark
    have hRead := c.repointedTreeEdgeMark_reads_label_diff p r start (oldLabelDartAt c p r start i.val)
    exact (Option.some.inj hMark).trans hRead
  · simp only [mark,repointedEdgeUpMark,ite_eq_right hUp,Option.map_none] at hMark
    cases hMark

set_option maxHeartbeats 2500000 in
/-- Both orientations of a real red edge retain their signed label
change when the recovered tree is read by the old traversal. -/
theorem repointedPlaneLabelledTree_contour_increment (i : RecoveredLabelRank c p r m hN hV root hRoot start) :
    (c.repointedMarkedTree_spatialVisit p r m hN hV root hRoot start i).targetLabel -
      (c.repointedMarkedTree_spatialVisit p r m hN hV root hRoot start i).sourceLabel =
      c.repointedContourOldTargetLabel p r start i.val - c.repointedContourOldLabel p r start i.val := by
  let t := recoveredLabelTree c p r m hN hV root hRoot start
  let visit := c.repointedMarkedTree_spatialVisit p r m hN hV root hRoot start
  change (visit i).targetLabel - (visit i).sourceLabel = _
  rcases DyckStep.dichotomy (visit i).visit.step with hUp | hDown
  · exact forward_up_increment c p r m hN hV root hRoot start i hUp
  · let j : RecoveredLabelRank c p r m hN hV root hRoot start := planeSpatialOpposite t 0 i
    have hStep := congrArg PlaneContourVisit.step (planeSpatialOpposite_visit t 0 i)
    have hj : (visit j).visit.step = U := by
      change (visit j).visit.step = ((planeSpatialUnlabelledVisit t 0 i).opposite).step at hStep
      rw [hStep]
      change (match (visit i).visit.step with | U => D | D => U) = U
      rw [hDown]
    have hh := forward_up_increment c p r m hN hV root hRoot start j hj
    change (visit j).targetLabel - (visit j).sourceLabel = _ at hh
    have hPair : oldLabelDartAt c p r start j.val =
        (c.repointedDiagonalFlip p r) (oldLabelDartAt c p r start i.val) :=
      c.repointedMarkedTree_index_opposite_dart p r m hN hV root hRoot start i
    have hOpp : planeSpatialOpposite t 0 j = i := planeSpatialOpposite_involutive t 0 i
    have hReadI : (visit i).targetLabel = (visit j).sourceLabel :=
      planeSpatialContour_targetLabel_eq_opposite_sourceLabel t 0 i
    have hReadJ : (visit j).targetLabel = (visit i).sourceLabel := by
      have h := planeSpatialContour_targetLabel_eq_opposite_sourceLabel t 0 j
      rw [hOpp] at h
      exact h
    have hOldT : c.repointedContourOldTargetLabel p r start j.val = c.repointedContourOldLabel p r start i.val := by
      unfold repointedContourOldTargetLabel repointedContourOldLabel
      let d := oldLabelDartAt c p r start i.val
      have hFlip : (c.repointedDiagonalFlip p r) ((c.repointedDiagonalFlip p r) d) = d :=
        (c.repointedDiagonalFlip p r).left_inv d
      rw [hPair,hFlip]
    have hOldS : c.repointedContourOldLabel p r start j.val = c.repointedContourOldTargetLabel p r start i.val := by
      unfold repointedContourOldTargetLabel repointedContourOldLabel
      rw [hPair]
    rw [hReadJ,←hReadI,hOldT,hOldS] at hh
    omega

set_option maxHeartbeats 2500000 in
/-- The original traversal's source labels equal the graph-distance
labels shifted by the actual recovered root label. -/
theorem repointedPlaneLabelledTree_contour_label (i : RecoveredLabelRank c p r m hN hV root hRoot start) :
    (c.repointedMarkedTree_spatialVisit p r m hN hV root hRoot start i).sourceLabel =
      c.repointedContourOldLabel p r start i.val := by
  let t := recoveredLabelTree c p r m hN hV root hRoot start
  let visits := originalPlaneSpatialContour t 0
  have hAll (k : ℕ) (hk : k < visits.length) :
      (visits.get ⟨k,hk⟩).sourceLabel = c.repointedContourOldLabel p r start k := by
    induction k with
    | zero =>
      unfold repointedContourOldLabel oldLabelDartAt
      rw [pow_zero,Equiv.Perm.one_apply,c.repointedTreeLabel_root]
      exact planeSpatialContour_first_sourceLabel_zero t hk
    | succ k ih =>
      let d : PlaneSpatialRank t 0 := ⟨k,show k < visits.length from Nat.lt_trans (Nat.lt_succ_self _) hk⟩
      let e : PlaneSpatialRank t 0 := ⟨k+1,hk⟩
      have hc := planeSpatialContour_cyclic_source t 0 d
      change (visits.get d).visit.target =
        (visits.get ⟨(k+1)%visits.length,Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩).visit.source at hc
      have he : (visits.get d).visit.target = (visits.get e).visit.source := by
        have hIndex : (⟨(k+1)%visits.length,Nat.mod_lt _ (Nat.zero_lt_of_lt hk)⟩ : Fin visits.length) = e :=
          Fin.ext (Nat.mod_eq_of_lt hk)
        rwa [hIndex] at hc
      have ht := (originalPlaneSpatialContour_address_labels t 0 (visits.get d) (List.get_mem _ d)).2
      have hs := (originalPlaneSpatialContour_address_labels t 0 (visits.get e) (List.get_mem _ e)).1
      rw [he,hs] at ht
      have hLabel : (visits.get e).sourceLabel = (visits.get d).targetLabel := Option.some.inj ht
      have hRead := c.repointedPlaneLabelledTree_contour_increment p r m hN hV root hRoot start d
      change (visits.get d).targetLabel - (visits.get d).sourceLabel =
        c.repointedContourOldTargetLabel p r start k - c.repointedContourOldLabel p r start k at hRead
      have hPrior : (visits.get d).sourceLabel = c.repointedContourOldLabel p r start k := ih (by omega)
      have hEndpoint : c.repointedContourOldLabel p r start (k+1) = c.repointedContourOldTargetLabel p r start k := by
        unfold repointedContourOldLabel repointedContourOldTargetLabel oldLabelDartAt
        rw [pow_succ',Equiv.Perm.mul_apply,c.repointedContourCycle_endpoint p r m hN hV]
      change (visits.get e).sourceLabel = c.repointedContourOldLabel p r start (k+1)
      rw [hLabel,hEndpoint]
      omega
  exact hAll i.val i.isLt

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
