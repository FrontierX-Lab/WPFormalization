import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinarySpatialPreorder
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalChildLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalPreorderHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualContourSignedLabelJumps

/-! The spatial preorder labels are the actual labels on the descending
visits of the original complete cubic contour. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot HeadBlob BoundaryPayload
open WP.V5.Brownian.BC.Geometry

private def spatialPhysicalChild (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) : OrdinaryExplorationTree :=
  let r := ordinaryRootReadout t.val.val
  let h := ordinaryRootReadout_child_strict_and_size t j
  ⟨⟨r.2.2 j,h.1⟩,h.2.1⟩

private theorem spatialPhysicalChild_size (t : OrdinaryExplorationTree)
    (j : OrdinaryRootBlackSlot (ordinaryRootReadout t.val.val).1.1
      (ordinaryRootReadout t.val.val).1.2) :
    (spatialPhysicalChild t j).val.val.1.numLeaves < t.val.val.1.numLeaves :=
  (ordinaryRootReadout_child_strict_and_size t j).2.2

private theorem physical_preorder_port_path_valid (t : OrdinaryExplorationTree)
    (p : List (List Bool)) (hp : p ∈ actualOrdinaryPreorderPortPaths t) :
    ValidAddress (.inl t.val.val) p.flatten := by
  change (traceFrom (.inl t.val.val) (.finite (decode t.val.val.1 t.val.val.2),0)
    p.flatten).isSome
  rw [traceFrom_finite_isSome]
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction generalizing p with
  | h t ih =>
    rw [actualOrdinaryPreorderPortPaths] at hp
    obtain hp | hp := List.mem_cons.mp hp
    · subst p
      rfl
    · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hj
      have hq' := ih (spatialPhysicalChild t j) (spatialPhysicalChild_size t j) q hq
      rw [List.flatten_cons,ordinary_physical_treeAfter_append
        (actual_ordinary_child_at_physical_address t.val j)]
      exact hq'

/-- The native marked displacements accumulated in ordinary preorder are
exactly the full physical trace labels on the corresponding port paths. -/
theorem ordinarySpatialPreorder_labels_eq_physicalTrace (t : OrdinaryExplorationTree)
    (d : ℕ) (L : ℝ) :
    (ordinarySpatialPreorder t d L).map OrdinarySpatialVisit.label =
      (actualOrdinaryPreorderPortPaths t).map (fun p =>
        L + ((trace (.inl t.val.val) p.flatten).map Prod.snd).getD 0) := by
  let size := measure (fun t : OrdinaryExplorationTree => t.val.val.1.numLeaves)
  induction t using size.wf.induction generalizing d L with
  | h t ih =>
    let r := ordinaryRootReadout t.val.val
    let slots := ordinaryRootBlackOrder r.1
    let child := spatialPhysicalChild t
    let addr := ordinaryRootBlackChildAddress r
    let Δ := fun j =>
      actualBlackMutantPhysicalLabelIncrement (actualOrdinaryMarkedPhysicalChild r j)
    have hL (j : OrdinaryRootBlackSlot r.1.1 r.1.2) := ih (child j)
      (spatialPhysicalChild_size t j) (d+1) (L + Δ j)
    have hWord : ordinarySpatialPreorder t d L =
        ⟨slots.length,d,L⟩ :: slots.flatMap
          (fun j => ordinarySpatialPreorder (child j) (d + 1) (L + Δ j)) := by
      rw [ordinarySpatialPreorder]
      rfl
    have hPaths : actualOrdinaryPreorderPortPaths t = [] :: slots.flatMap (fun j =>
        (actualOrdinaryPreorderPortPaths (child j)).map (List.cons (addr j))) := by
      rw [actualOrdinaryPreorderPortPaths]
      rfl
    rw [hWord,hPaths]
    simp only [List.map_cons,List.map_flatMap,List.map_map]
    have hRoot : ((trace (.inl t.val.val) (List.flatten ([] : List (List Bool)))).map
        Prod.snd).getD 0 = 0 := rfl
    rw [hRoot,add_zero]
    congr 1
    apply congrArg (List.flatMap · slots)
    funext j
    rw [hL j]
    apply List.map_congr_left
    intro q hq
    change L + Δ j + ((trace (.inl (r.2.2 j)) q.flatten).map Prod.snd).getD 0 =
      L + ((trace (.inl t.val.val) ((addr j :: q).flatten)).map Prod.snd).getD 0
    have hv : ValidAddress (.inl (r.2.2 j)) q.flatten :=
      physical_preorder_port_path_valid (child j) q hq
    rw [List.flatten_cons,actualOrdinary_black_child_signed_label t.val j q.flatten hv,
      actualOrdinary_black_child_label_eq_markedRoot t.val j]
    exact add_assoc _ _ _

/-- The label of an actual ordinary preorder vertex and that of its
actual signed binary contour entry are literally the same finite label. -/
theorem ordinarySpatialPreorder_label_eq_physicalEntry (t : OrdinaryExplorationTree)
    (i : ℕ) (hi : i < (ordinaryMarkedWordReadout t.val.val).length) :
    ∃ j : Fin (finiteContourEdgeVisits t.val.val).length,
      (finiteContourSignedVisitLabels t.val.val)[j.val]? =
        ((ordinarySpatialPreorder t 0 0)[i]?).map OrdinarySpatialVisit.label := by
  obtain ⟨p,hp,_,j,_,_,hEntry,_⟩ :=
    actualOrdinaryMarkedWordReadout_physical_entry_height t i hi
  have hLabels := congrArg (fun z : List ℝ => z[i]?)
    (ordinarySpatialPreorder_labels_eq_physicalTrace t 0 0)
  simp only [List.getElem?_map, hp, Option.map_some, zero_add] at hLabels
  refine ⟨j,?_⟩
  rw [hLabels,finiteContourSignedVisitLabels,List.getElem?_map,
    List.getElem?_eq_getElem j.isLt]
  change Option.map _ (some ((finiteContourEdgeVisits t.val.val).get j)) = _
  rw [hEntry]
  rfl

end WP.V5.Brownian.BC.OrdinaryOffspring
