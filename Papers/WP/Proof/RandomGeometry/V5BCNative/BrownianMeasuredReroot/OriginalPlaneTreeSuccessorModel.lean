import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformPlaneLabelledTrees
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDarts

/-! The unrestricted labelled plane tree supplies an actual finite
successor contour with the same ordered visits, endpoint addresses,
labels, and wraparound step. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

private abbrev SpatialTree := BinaryTree (Fin 3)

private def sourceData (d : SpatialPlaneContourVisit) : PlaneAddress × ℤ :=
  (d.visit.source,d.sourceLabel)

/-- Actual vertices seen by the original spatial contour. Repeated visits
at the same address carry one and the same label. -/
abbrev PlaneSpatialVertex (t : SpatialTree) (z : ℤ) :=
  {x : PlaneAddress × ℤ // x ∈ (originalPlaneSpatialContour t z).map sourceData}

abbrev PlaneSpatialRank (t : SpatialTree) (z : ℤ) := Fin (originalPlaneSpatialContour t z).length

/-- The actual vertex at the source of a numbered original visit. -/
def planeSpatialVertexAt (t : SpatialTree) (z : ℤ) (i : PlaneSpatialRank t z) : PlaneSpatialVertex t z :=
  ⟨sourceData ((originalPlaneSpatialContour t z).get i),
    List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩⟩

private theorem planeSpatialVertexAt_surjective (t : SpatialTree) (z : ℤ) :
    Function.Surjective (planeSpatialVertexAt t z) := by
  intro x
  obtain ⟨d,hd,he⟩ := List.mem_map.mp x.property
  obtain ⟨i,hi,he'⟩ := List.mem_iff_getElem.mp hd
  exact ⟨⟨i,hi⟩,Subtype.ext ((congrArg sourceData he').trans he)⟩

/-- On actual contour vertices the address alone determines the integer label. -/
theorem planeSpatialVertex_address_injective (t : SpatialTree) (z : ℤ) :
    Function.Injective (fun x : PlaneSpatialVertex t z => x.val.1) := by
  intro x y h
  obtain ⟨d,hd,he⟩ := List.mem_map.mp x.property
  obtain ⟨e,heMem,he'⟩ := List.mem_map.mp y.property
  have hx := (originalPlaneSpatialContour_address_labels t z d hd).1
  have hy := (originalPlaneSpatialContour_address_labels t z e heMem).1
  have hc : d.visit.source = e.visit.source :=
    (congrArg Prod.fst he).trans (h.trans (congrArg Prod.fst he').symm)
  rw [hc,hy] at hx
  exact Subtype.ext (he.symm.trans ((Prod.ext hc (Option.some.inj hx.symm)).trans he'))

theorem planeSpatialContour_cyclic_source (t : SpatialTree) (z : ℤ) (i : PlaneSpatialRank t z) :
    ((originalPlaneSpatialContour t z).get i).visit.target =
    ((originalPlaneSpatialContour t z).get
      ⟨(i.val + 1) % (originalPlaneSpatialContour t z).length, Nat.mod_lt _ i.isLt.bot_lt⟩).visit.source := by
  let W := originalPlaneSpatialContour t z
  have hClosed : PlaneContourFromTo (W.map SpatialPlaneContourVisit.visit) [] [] := by
    change PlaneContourFromTo ((originalPlaneSpatialContour t z).map SpatialPlaneContourVisit.visit) [] []
    rw [originalPlaneSpatialContour_forget]
    exact planeContour_from_root_to_root _
  have hLen : (W.map SpatialPlaneContourVisit.visit).length = W.length :=
    List.length_map SpatialPlaneContourVisit.visit
  let j : Fin (W.map SpatialPlaneContourVisit.visit).length := Fin.cast hLen.symm i
  have h := planeContourFromTo_wrap_next _ [] hClosed j
  simpa only [List.get_eq_getElem,List.getElem_map,List.length_map,Fin.val_cast,j,W] using h

private theorem planeSpatialContour_succ_label_bound (t : SpatialTree) (z : ℤ) (i : PlaneSpatialRank t z) :
    (planeSpatialVertexAt t z i).val.2 ≤
      (planeSpatialVertexAt t z
        ⟨(i.val + 1) % (originalPlaneSpatialContour t z).length, Nat.mod_lt _ i.isLt.bot_lt⟩).val.2 + 1 := by
  let j : PlaneSpatialRank t z := ⟨(i.val + 1) % (originalPlaneSpatialContour t z).length,
    Nat.mod_lt _ i.isLt.bot_lt⟩
  let d := (originalPlaneSpatialContour t z).get i
  let e := (originalPlaneSpatialContour t z).get j
  have hAddress : d.visit.target = e.visit.source := planeSpatialContour_cyclic_source t z i
  have hd := (originalPlaneSpatialContour_address_labels t z d (List.get_mem _ i)).2
  have he := (originalPlaneSpatialContour_address_labels t z e (List.get_mem _ j)).1
  rw [hAddress,he] at hd
  have hLabel : e.sourceLabel = d.targetLabel := Option.some.inj hd
  have hBound := originalPlaneSpatialContour_increment_bound t z d (List.get_mem _ i)
  change d.sourceLabel ≤ e.sourceLabel + 1
  rw [hLabel]
  have hIneq := (abs_le.mp hBound).1
  omega

/-- The literal successor-map input at positive contour length. Both
the rooted plane traversal and the spatial labels are read from the
chosen classical finite tree. -/
def planeSpatialFiniteLabelledContour (t : SpatialTree) (z : ℤ)
    (h : 0 < (originalPlaneSpatialContour t z).length) :
    FiniteLabelledContour (PlaneSpatialVertex t z) (originalPlaneSpatialContour t z).length where
  size_pos := h
  vertex := planeSpatialVertexAt t z
  visits := planeSpatialVertexAt_surjective t z
  label x := x.val.2
  label_step := planeSpatialContour_succ_label_bound t z

/-- The complete uniform input at positive size supplies the original
successor graph data with exactly `2n` spatial visits. -/
theorem originalPlaneSpatialContour_duration {n : ℕ} (q : PlaneLabelledTree n) :
    (originalPlaneSpatialContour (originalPlaneSpatialTree q) 0).length = 2 * n := by
  rw [← List.length_map (f := SpatialPlaneContourVisit.visit),originalPlaneSpatialContour_forget,
    originalPlaneSpatialTree_forget,planeContour_dyck_duration,q.1.property]

def originalPlaneLabelledTreeContour {n : ℕ} (hn : 0 < n) (q : PlaneLabelledTree n) :
    FiniteLabelledContour (PlaneSpatialVertex (originalPlaneSpatialTree q) 0)
      (originalPlaneSpatialContour (originalPlaneSpatialTree q) 0).length :=
  planeSpatialFiniteLabelledContour (originalPlaneSpatialTree q) 0 (by
    rw [originalPlaneSpatialContour_duration]
    omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
