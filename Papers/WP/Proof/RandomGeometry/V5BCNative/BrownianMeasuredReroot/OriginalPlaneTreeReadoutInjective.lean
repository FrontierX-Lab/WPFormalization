import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformPlaneLabelledTrees

/-! The ordered signed contour retains the complete original marked tree.
The vertical steps recover its Dyck shape, and the increments on the
first visits recover the exact mark array. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

/-- The original tree's mark order as a list over its literal finite size. -/
theorem originalPlaneSpatialTree_markOrder {n : ℕ} (q : PlaneLabelledTree n) :
    planeMarkOrder (originalPlaneSpatialTree q) = List.ofFn q.2 := by
  unfold originalPlaneSpatialTree
  rw [attachPlaneEdgeMarks_markOrder]
  exact (List.ofFn_congr ((DyckWord.numNodes_toTree q.1.val).trans q.1.property) _).trans (by
    apply congrArg List.ofFn
    funext i
    apply congrArg q.2
    exact Fin.ext rfl)

/-- The signed increments on the original first visits recover all the edge marks. -/
theorem originalPlaneSpatialContour_mark_readout {n : ℕ} (q : PlaneLabelledTree n) :
    (originalPlaneSpatialContour (originalPlaneSpatialTree q) 0).filterMap
        originalPlaneUpIncrement =
      List.ofFn (fun i : Fin n => ((q.2 i).val : ℤ) - 1) := by
  rw [originalPlaneSpatialContour_upIncrements,originalPlaneSpatialTree_markOrder]
  exact (List.ofFn_comp' q.2 (fun m => ((m.val : ℤ) - 1))).symm

/-- The direction of each live spatial visit recovers the exact original Dyck shape. -/
theorem originalPlaneSpatialContour_shape_readout {n : ℕ} (q : PlaneLabelledTree n) :
    (originalPlaneSpatialContour (originalPlaneSpatialTree q) 0).map
        (fun d => d.visit.step) = q.1.val.toList := by
  change (originalPlaneSpatialContour (originalPlaneSpatialTree q) 0).map
    (PlaneContourVisit.step ∘ SpatialPlaneContourVisit.visit) = _
  rw [←List.map_map,originalPlaneSpatialContour_forget,originalPlaneSpatialTree_forget,
    planeContour_steps,DyckWord.ofTree_toTree]

/-- Both components of the complete original uniform finite input are
determined by the exact ordered spatial contour. -/
theorem originalPlaneSpatialContour_input_injective (n : ℕ) :
    Function.Injective (fun q : PlaneLabelledTree n =>
      originalPlaneSpatialContour (originalPlaneSpatialTree q) 0) := by
  intro q q' h
  change originalPlaneSpatialContour (originalPlaneSpatialTree q) 0 =
    originalPlaneSpatialContour (originalPlaneSpatialTree q') 0 at h
  apply Prod.ext
  · apply Subtype.ext
    apply DyckWord.ext
    rw [←originalPlaneSpatialContour_shape_readout q,
      ←originalPlaneSpatialContour_shape_readout q',h]
  · have hm := congrArg (fun l => l.filterMap originalPlaneUpIncrement) h
    rw [originalPlaneSpatialContour_mark_readout,originalPlaneSpatialContour_mark_readout] at hm
    have hSigned := List.ofFn_injective hm
    funext i
    apply Fin.ext
    have hi := congrFun hSigned i
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
