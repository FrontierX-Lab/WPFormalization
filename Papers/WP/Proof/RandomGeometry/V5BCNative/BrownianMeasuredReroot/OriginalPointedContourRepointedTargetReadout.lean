import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedLabelReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedSuccessor

/-! The reconstructed marked tree's successor is the actual lower
endpoint corner of each original black edge. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm PublishedQuadrangulation

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)
  (hm : 0 < m) (start : RepointedDescendingDart c r)

private abbrev recoveredTargetTree : BinaryTree (Fin 3) :=
  originalPlaneSpatialTree (c.repointedPlaneLabelledTree p r m hN hV root hRoot start)

private abbrev RecoveredTargetRank : Type :=
  PlaneSpatialRank (recoveredTargetTree c p r m hN hV root hRoot start) 0

/-- The genuine old successor contour constructed from the recovered
marked tree, retaining its own actual red contour clock. -/
def repointedMarkedTree_targetContour :
    FiniteLabelledContour (PlaneSpatialVertex (recoveredTargetTree c p r m hN hV root hRoot start) 0)
      (originalPlaneSpatialContour (recoveredTargetTree c p r m hN hV root hRoot start) 0).length :=
  originalPlaneLabelledTreeContour hm (c.repointedPlaneLabelledTree p r m hN hV root hRoot start)

/-- The actual descending dart at one rank of the original traversal
of the recovered marked tree. -/
def repointedMarkedTree_targetDart (i : RecoveredTargetRank c p r m hN hV root hRoot start) :
    RepointedDescendingDart c r :=
  c.repointedContourIndex p r m hN hV root hRoot start
    (c.repointedMarkedTree_visitIndex p r m hN hV root hRoot start i)

private def targetOldDartAt (k : ℕ) : RepointedDescendingDart c r :=
  ((c.repointedContourCycle p r)^k) start

private def upperVertexDistance (d : RepointedDescendingDart c r) : ℕ :=
  c.contour.successorGraph.dist (c.dartVertex d.val) r

set_option maxHeartbeats 3000000 in
/-- Wrapping an unrolled rank gives the same physical descending dart. -/
theorem repointedMarkedTree_index_wrap (k : ℕ) :
    c.repointedMarkedTree_targetDart p r m hN hV root hRoot start
      ((c.repointedMarkedTree_targetContour p r m hN hV root hRoot hm start).wrap k) =
      targetOldDartAt c p r start k := by
  let l := (originalPlaneSpatialContour (recoveredTargetTree c p r m hN hV root hRoot start) 0).length
  have hLen : l = n :=
    (originalPlaneSpatialContour_duration (c.repointedPlaneLabelledTree p r m hN hV root hRoot start)).trans hN.symm
  let R := c.repointedContourCycle p r
  have hPeriod : orderOf R = n := c.repointedContourCycle_orderOf p r m hN hV root hRoot start
  change (R^(k%l)) start = (R^k) start
  have hMod : k%l = k%orderOf R := congrArg (fun z : ℕ => k%z) (hLen.trans hPeriod.symm)
  rw [hMod,pow_mod_orderOf]

set_option maxHeartbeats 3000000 in
private theorem repointedCorner_label (k : ℕ) :
    let C := c.repointedMarkedTree_targetContour p r m hN hV root hRoot hm start
    C.contour.label (C.contour.corner k) =
      (upperVertexDistance c r (targetOldDartAt c p r start k) : ℤ)-upperVertexDistance c r start := by
  intro C
  let i := C.wrap k
  rw [C.contour_corner,C.contour_label]
  have hPhysicalLabel : C.label (C.vertex i) =
      (c.repointedMarkedTree_spatialVisit p r m hN hV root hRoot start i).sourceLabel := rfl
  rw [hPhysicalLabel,c.repointedPlaneLabelledTree_contour_label p r m hN hV root hRoot start i]
  have hWrapped := c.repointedMarkedTree_index_wrap p r m hN hV root hRoot hm start k
  change targetOldDartAt c p r start i.val = targetOldDartAt c p r start k at hWrapped
  change (upperVertexDistance c r (targetOldDartAt c p r start i.val) : ℤ)-upperVertexDistance c r start = _
  rw [hWrapped]

set_option maxHeartbeats 3000000 in
private theorem repointedCorner_minimum :
    (c.repointedMarkedTree_targetContour p r m hN hV root hRoot hm start).contour.minimum =
      1 - (upperVertexDistance c r start : ℤ) := by
  let C := c.repointedMarkedTree_targetContour p r m hN hV root hRoot hm start
  let E := c.repointedContourIndex p r m hN hV root hRoot start
  let J := c.repointedMarkedTree_visitIndex p r m hN hV root hRoot start
  change C.contour.minimum = _
  have hOne : upperVertexDistance c r root = 1 := by
    have h := root.property
    rw [repointedDescends,hRoot,SimpleGraph.dist_self,zero_add] at h
    exact h.symm
  have hLower (a : RepointedDescendingDart c r) : 1 ≤ upperVertexDistance c r a := by
    have h := a.property
    change c.dualLow r a + 1 = upperVertexDistance c r a at h
    omega
  let i := J.symm (E.symm root)
  have hi : targetOldDartAt c p r start i.val = root := by
    change E (J i) = root
    rw [show J i = E.symm root from J.apply_symm_apply _,Equiv.apply_symm_apply]
  have hAtRoot := repointedCorner_label c p r m hN hV root hRoot hm start i.val
  change C.contour.label (C.contour.corner i.val) = _ at hAtRoot
  rw [hi,hOne,C.contour_corner_fin] at hAtRoot
  have hUpper := C.contour.minimum_le (C.vertex i)
  rw [hAtRoot] at hUpper
  obtain ⟨a,ha⟩ := C.contour.minimum_attained
  obtain ⟨j,rfl⟩ := C.visits a
  have hAtMin := repointedCorner_label c p r m hN hV root hRoot hm start j.val
  change C.contour.label (C.contour.corner j.val) = _ at hAtMin
  rw [C.contour_corner_fin,ha] at hAtMin
  have hLo := hLower (targetOldDartAt c p r start j.val)
  omega

set_option maxHeartbeats 3000000 in
/-- The original successor has the added endpoint exactly when the
actual black edge ends at the newly distinguished vertex. -/
theorem repointedMarkedTree_target_none_iff (i : RecoveredTargetRank c p r m hN hV root hRoot start) :
    let C := c.repointedMarkedTree_targetContour p r m hN hV root hRoot hm start
    let d := c.repointedMarkedTree_targetDart p r m hN hV root hRoot start i
    C.target i = none ↔ c.dartVertex (dartFlip d.val) = r := by
  intro C d
  have hLabel := repointedCorner_label c p r m hN hV root hRoot hm start i.val
  change C.contour.label (C.contour.corner i.val) = _ at hLabel
  rw [C.contour_corner_fin,C.contour_label] at hLabel
  have h := d.property
  change c.contour.successorGraph.dist (c.dartVertex (dartFlip d.val)) r + 1 = upperVertexDistance c r d at h
  change C.label (C.vertex i) = (upperVertexDistance c r d : ℤ)-upperVertexDistance c r start at hLabel
  have hMinimum := repointedCorner_minimum c p r m hN hV root hRoot hm start
  change C.contour.minimum = _ at hMinimum
  rw [C.target_eq_none_iff,hLabel,hMinimum]
  constructor
  · intro hLabelMin
    apply ((c.repointed_successorGraph_connected).dist_eq_zero_iff).mp
    omega
  · intro hVertex
    rw [hVertex,SimpleGraph.dist_self,zero_add] at h
    omega

set_option maxHeartbeats 3000000 in
/-- Away from the distinguished point, the reconstructed successor
lands on the actual preceding descending corner of the lower dart. -/
theorem repointedMarkedTree_target_eq_host (i : RecoveredTargetRank c p r m hN hV root hRoot start)
    (hi : c.dartVertex (dartFlip (c.repointedMarkedTree_targetDart p r m hN hV root hRoot start i).val) ≠ r) :
    let C := c.repointedMarkedTree_targetContour p r m hN hV root hRoot hm start
    let atRank := c.repointedMarkedTree_targetDart p r m hN hV root hRoot start
    (C.target i).map atRank = some (c.incomingHostCorner p r m hN hV (dartFlip (atRank i).val) hi) := by
  intro C atRank
  let d := atRank i
  let e := c.incomingHostCorner p r m hN hV (dartFlip d.val) hi
  let R := c.repointedContourCycle p r
  change (C.target i).map atRank = some e
  have hLow : 0 < c.dualLow r d := (c.repointed_successorGraph_connected).pos_dist_of_ne hi
  obtain ⟨j,hj₀,hjn,hHit,hEnd,hBefore⟩ := c.repointedContour_firstLower p r m hN hV root hRoot d hLow
  have hAdvance (k : ℕ) : ((R : RepointedDescendingDart c r → RepointedDescendingDart c r)^[k]) d =
      targetOldDartAt c p r start (i.val+k) := by
    have hD : d = (R^i.val) start := rfl
    unfold targetOldDartAt
    change ((R : RepointedDescendingDart c r → RepointedDescendingDart c r)^[k]) d = (R^(i.val+k)) start
    rw [← Equiv.Perm.coe_pow,hD,← Equiv.Perm.mul_apply,← pow_add,add_comm k i.val]
  have hJ : targetOldDartAt c p r start (i.val+j) = e := (hAdvance j).symm.trans hHit
  have hUpper : upperVertexDistance c r d = c.dualLow r d + 1 := d.property.symm
  have hRead (k : ℕ) : C.contour.label (C.contour.corner k) =
      (upperVertexDistance c r (targetOldDartAt c p r start k) : ℤ)-upperVertexDistance c r start :=
    repointedCorner_label c p r m hN hV root hRoot hm start k
  have hSuccessor : C.contour.IsSuccessorCorner i.val (i.val+j) := by
    refine ⟨by omega,?_,?_⟩
    · rw [hRead,hRead,hJ]
      change (upperVertexDistance c r e : ℤ)-upperVertexDistance c r start+1 =
        (upperVertexDistance c r d : ℤ)-upperVertexDistance c r start
      change upperVertexDistance c r e = c.dualLow r d at hEnd
      omega
    · intro k hki hkj
      let t := k-i.val
      have ht : t < j := by dsimp only [t]; omega
      have hAbove := hBefore t ht
      change c.dualLow r d < upperVertexDistance c r (((R : RepointedDescendingDart c r → RepointedDescendingDart c r)^[t]) d) at hAbove
      rw [hAdvance t,show i.val+t=k by dsimp only [t]; omega] at hAbove
      rw [hRead,hRead]
      change (upperVertexDistance c r d : ℤ)-upperVertexDistance c r start ≤
        (upperVertexDistance c r (targetOldDartAt c p r start k) : ℤ)-upperVertexDistance c r start
      omega
  have hT := C.target_eq_of_unrolled i.val (some (i.val+j)) hSuccessor
  have hWrap : C.wrap i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hWrap,Option.map_some] at hT
  have hAt : atRank (C.wrap (i.val+j)) = targetOldDartAt c p r start (i.val+j) :=
    c.repointedMarkedTree_index_wrap p r m hN hV root hRoot hm start (i.val+j)
  rw [hT,Option.map_some,hAt,hJ]

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
