import Papers.WP.Proof.Local.MarkedVisitBound

/-! Find the genuine contour visit at the preceding ordinary boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem port_exit (t : OrdinaryExplorationTree) {p : List (List Bool)}
    (hp : p ∈ actualOrdinaryPreorderPortPaths t) :
    (finiteContourEdgeVisits t.val.val)[contourExitIndex
      (WP.V5.Brownian.BC.decode t.val.val.1 t.val.val.2) p.flatten]? = some (p.flatten,false) := by
  obtain ⟨i,hi,hp⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨_,_,_,hz,_,_⟩ := actualOrdinaryPreorderPortPaths_subtree_marked_block t i p
    (by rw [List.getElem?_eq_getElem hi,hp])
  exact (contourEdgeVisits_exitIndex_spec hz).1

theorem visit_boundary_index {N : ℕ} (t : OrdinaryExplorationTree)
    (hc : patchControl N t.val.val) {i : ℕ} {q : List Bool × Bool}
    (h : (finiteContourEdgeVisits t.val.val)[i]? = some q) :
    ∃ p ∈ actualOrdinaryPreorderPortPaths t, ∃ (b : ℕ) (a : Bool),
      (finiteContourEdgeVisits t.val.val)[b]? = some (p.flatten,a) ∧ b ≤ i ∧
      (i : ℝ) - b ≤ patchRadius N ∧
      (b = contourEntryIndex (WP.V5.Brownian.BC.decode t.val.val.1 t.val.val.2) p.flatten ∨
       b = contourExitIndex (WP.V5.Brownian.BC.decode t.val.val.1 t.val.val.2) p.flatten) := by
  obtain ⟨u,p,_,b,hp,hu,_,_,hl,hh,he⟩ :=
    actualOrdinaryPreorderPortPaths_physical_visit_near_same_patch_boundary t i q h
  have hw := hc t rfl _ hp u hu
  change i + 1 ≤ b + ordinaryRootPhysicalVisitCount u.val.val at hh
  have hd {j : ℕ} (hj : b = j + 1) : j ≤ i ∧ (i : ℝ) - j ≤ patchRadius N := by
    have hx : i ≤ ordinaryRootPhysicalVisitCount u.val.val + j := by omega
    exact ⟨by omega,(sub_le_iff_le_add.mpr (by exact_mod_cast hx)).trans hw⟩
  rcases he with he|⟨j,hj,he⟩
  · exact ⟨p,hp,_,true,contourEdgeVisits_getElem?_entryIndex _ _ (by rw [hu];rfl),
      (hd he).1,(hd he).2,Or.inl rfl⟩
  have ha := port_exit t hj
  simp only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] at ha
  refine ⟨_,hj,_,false,?_,(hd he).1,(hd he).2,Or.inr ?_⟩
  · simpa only [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] using ha
  simp

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
