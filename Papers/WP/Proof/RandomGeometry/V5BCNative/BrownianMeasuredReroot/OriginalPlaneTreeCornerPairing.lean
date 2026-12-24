import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistinctVisits
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSuccessorModel
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourVertexRotation

/-! The literal reversal of the actual edge visits in a classical
labelled plane contour supplies the opposite-corner pairing used by
the successor-map rotation. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

variable (t : BinaryTree (Fin 3)) (z : ℤ)

/-- The actual numbered visit, retaining its addresses and direction. -/
def planeSpatialUnlabelledVisit (i : PlaneSpatialRank t z) : PlaneContourVisit :=
  ((originalPlaneSpatialContour t z).get i).visit

private theorem planeSpatialUnlabelledVisit_injective :
    Function.Injective (planeSpatialUnlabelledVisit t z) := by
  let w := originalPlaneSpatialContour t z
  have hLen : (w.map SpatialPlaneContourVisit.visit).length = w.length :=
    List.length_map SpatialPlaneContourVisit.visit
  have hN : (w.map SpatialPlaneContourVisit.visit).Nodup := by
    change ((originalPlaneSpatialContour t z).map SpatialPlaneContourVisit.visit).Nodup
    rw [originalPlaneSpatialContour_forget]
    exact planeContour_nodup _
  intro i j h
  have he : (w.map SpatialPlaneContourVisit.visit).get (Fin.cast hLen.symm i) =
      (w.map SpatialPlaneContourVisit.visit).get (Fin.cast hLen.symm j) := by
    simpa only [planeSpatialUnlabelledVisit,List.get_eq_getElem,List.getElem_map,Fin.val_cast] using h
  exact Fin.ext (congrArg (fun x : Fin (w.map SpatialPlaneContourVisit.visit).length => x.val)
    (hN.injective_get he))

private theorem planeSpatialUnlabelledVisit_opposite_exists (i : PlaneSpatialRank t z) :
    ∃ j, planeSpatialUnlabelledVisit t z j = (planeSpatialUnlabelledVisit t z i).opposite := by
  let w := originalPlaneSpatialContour t z
  have hMem : planeSpatialUnlabelledVisit t z i ∈ w.map SpatialPlaneContourVisit.visit :=
    List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩
  have hEq : w.map SpatialPlaneContourVisit.visit =
      planeContour (BinaryTree.map (fun _ => ()) t) := originalPlaneSpatialContour_forget t z
  rw [hEq] at hMem
  have hRev := planeContour_opposite_mem _ _ hMem
  rw [←hEq] at hRev
  obtain ⟨e,he,heRev⟩ := List.mem_map.mp hRev
  obtain ⟨j,hj,hj'⟩ := List.mem_iff_getElem.mp he
  exact ⟨⟨j,hj⟩,(congrArg SpatialPlaneContourVisit.visit hj').trans heRev⟩

/-- The unique opposite original visit of the same addressed edge. -/
def planeSpatialOpposite (i : PlaneSpatialRank t z) : PlaneSpatialRank t z :=
  (planeSpatialUnlabelledVisit_opposite_exists t z i).choose

theorem planeSpatialOpposite_visit (i : PlaneSpatialRank t z) :
    planeSpatialUnlabelledVisit t z (planeSpatialOpposite t z i) =
      (planeSpatialUnlabelledVisit t z i).opposite :=
  (planeSpatialUnlabelledVisit_opposite_exists t z i).choose_spec

theorem planeSpatialOpposite_involutive : Function.Involutive (planeSpatialOpposite t z) := by
  intro i
  apply planeSpatialUnlabelledVisit_injective t z
  rw [planeSpatialOpposite_visit,planeSpatialOpposite_visit,PlaneContourVisit.opposite_opposite]

theorem planeSpatialOpposite_ne_self (i : PlaneSpatialRank t z) :
    planeSpatialOpposite t z i ≠ i := by
  intro he
  have h := planeSpatialOpposite_visit t z i
  rw [he] at h
  exact (planeSpatialUnlabelledVisit t z i).opposite_ne_self h.symm

/-- The pairing for the original successor rotation is determined by
the real contour edges and uses their literal cyclic endpoints. -/
def planeSpatialOppositeCornerPairing (h : 0 < (originalPlaneSpatialContour t z).length) :
    (planeSpatialFiniteLabelledContour t z h).OppositeCornerPairing where
  flip := ⟨planeSpatialOpposite t z,planeSpatialOpposite t z,
    planeSpatialOpposite_involutive t z,planeSpatialOpposite_involutive t z⟩
  involutive := planeSpatialOpposite_involutive t z
  flip_ne_self := planeSpatialOpposite_ne_self t z
  start_at_reverse i := by
    apply planeSpatialVertex_address_injective t z
    have hRev := congrArg PlaneContourVisit.source (planeSpatialOpposite_visit t z i)
    change (planeSpatialUnlabelledVisit t z (planeSpatialOpposite t z i)).source =
      (planeSpatialUnlabelledVisit t z ((planeSpatialFiniteLabelledContour t z h).wrap
        (i.val+1))).source
    exact hRev.trans (planeSpatialContour_cyclic_source t z i)

/-- The original classical random tree has the opposite pairing of
its own actual adjacent visits. -/
def originalPlaneLabelledTreePairing {n : ℕ} (hn : 0 < n) (q : PlaneLabelledTree n) :
    (originalPlaneLabelledTreeContour hn q).OppositeCornerPairing :=
  planeSpatialOppositeCornerPairing _ _ _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
