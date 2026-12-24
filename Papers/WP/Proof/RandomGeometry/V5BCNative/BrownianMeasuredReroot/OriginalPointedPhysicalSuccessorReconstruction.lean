import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedPhysicalSuccessorQuotients

/-! Recover the original incidence and the original shifted labels from the actual
successor-map cells. The two outgoing darts in each successor face determine the old edge. -/

set_option autoImplicit false

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

private theorem physicalContourVisit_exists (t : FiniteTree) (p : Edge (.inl t)) (d : Bool) :
    ∃ i : PhysicalContourRank t, physicalContourVisit t i = (p.val, d) := by
  have hm : (p.val, d) ∈ finiteContourEdgeVisits t := by
    apply List.mem_of_mem_filter
    rw [finiteContourEdgeVisits_filter_actual_edge, ite_eq_left p.property]
    cases d <;> simp
  exact ⟨⟨(finiteContourEdgeVisits t).idxOf (p.val, d),
    List.idxOf_lt_length_of_mem hm⟩, List.getElem_idxOf _⟩

private theorem exists_visit_of_adjacentSides (t : FiniteTree) {v w : Vertex (.inl t)}
    {j k : Fin 3} (h : AdjacentSides (.inl t) v j w k) :
    ∃ i, physicalContourStartVertex t i = v ∧ physicalContourEndVertex t i = w := by
  obtain ⟨_, p, hw, hp⟩ := h
  have hv : ValidAddress (.inl t) p := by simpa only [hw] using w.property
  obtain ⟨i, hi⟩ := physicalContourVisit_exists t ⟨p, hv⟩ true
  refine ⟨i, Subtype.ext ?_, Subtype.ext ?_⟩
  · change contourVisitStart (physicalContourVisit t i) = v.val
    rw [hi]
    rcases hp with ⟨rfl, hv, _⟩ | ⟨q, b, rfl, hv, _⟩
    · exact hv.symm
    · rw [hv]
      cases q with
      | nil => rfl
      | cons a q =>
        change some (((a :: q) ++ [b]).dropLast) = some (a :: q)
        rw [List.dropLast_concat]
  · change contourVisitEnd (physicalContourVisit t i) = w.val
    rw [hi]
    exact hw.symm

variable (t : FiniteTree) (label : Vertex (.inl t) → ℤ)
  (hlabel : ∀ v w, contourNeighbors (.inl t) v w → label v ≤ label w + 1)

local notation "C" => physicalFiniteLabelledContour t label hlabel

/-- The two outgoing darts in one successor face pick out an edge of the old tree.
The indicated endpoints are vertex cycles of the successor map. -/
def physicalSuccessorRecoveredAdjacency
    (x y : PhysicalSuccessorVertex t label hlabel) : Prop :=
  ∃ (i j : PhysicalContourRank t), i ≠ j ∧
    (⟦(i, false)⟧ : PhysicalSuccessorFace t label hlabel) = ⟦(j, false)⟧ ∧
    x = ⟦(i, false)⟧ ∧ y = ⟦(j, false)⟧

private theorem recovered_of_visit (i : PhysicalContourRank t) :
    physicalSuccessorRecoveredAdjacency t label hlabel ⟦(i, false)⟧
      ⟦(physicalContourEdgeFlip t i, false)⟧ := by
  refine ⟨i, physicalContourEdgeFlip t i, (physicalContourEdgeFlip_ne_self t i).symm, ?_, rfl, rfl⟩
  apply (physicalSuccessorFaceEquivOriginalEdge t label hlabel).injective
  rw [physicalSuccessorFaceEquivOriginalEdge_outgoing,
    physicalSuccessorFaceEquivOriginalEdge_outgoing]
  exact (physicalContourUnderlyingEdge_eq_iff t _ _).mpr (.inr rfl)

/-- The recovered incidence is the original adjacency, including the original
root edge. The extra distinguished point has no incident recovered edge. -/
theorem physicalSuccessorRecoveredAdjacency_iff
    (x y : PhysicalSuccessorVertex t label hlabel) :
    physicalSuccessorRecoveredAdjacency t label hlabel x y ↔
      ∃ v w, physicalSuccessorVertexEquiv t label hlabel x = some v ∧
        physicalSuccessorVertexEquiv t label hlabel y = some w ∧
        contourNeighbors (.inl t) v w := by
  constructor
  · rintro ⟨i, j, hne, hface, rfl, rfl⟩
    have h := congrArg (physicalSuccessorFaceEquivOriginalEdge t label hlabel) hface
    rw [physicalSuccessorFaceEquivOriginalEdge_outgoing,
      physicalSuccessorFaceEquivOriginalEdge_outgoing] at h
    rcases (physicalContourUnderlyingEdge_eq_iff t i j).mp h with rfl | rfl
    · exact False.elim (hne rfl)
    · refine ⟨physicalContourStartVertex t i, physicalContourEndVertex t i, rfl, ?_, ?_⟩
      · rw [physicalSuccessorVertexEquiv_mk]
        change some (physicalContourStartVertex t (physicalContourEdgeFlip t i)) = _
        rw [physicalContourEdgeFlip_start_eq_end]
      · exact physicalContourVisit_actual_adjacency t i
  · rintro ⟨v, w, hx, hy, _, _, hadj | hadj⟩
    · obtain ⟨i, hi, hj⟩ := exists_visit_of_adjacentSides t hadj
      have hx' : x = ⟦(i, false)⟧ :=
        (physicalSuccessorVertexEquiv t label hlabel).injective (hx.trans (congrArg some hi).symm)
      have hy' : y = ⟦(physicalContourEdgeFlip t i, false)⟧ :=
        (physicalSuccessorVertexEquiv t label hlabel).injective
          (hy.trans (congrArg some ((physicalContourEdgeFlip_start_eq_end t i).trans hj)).symm)
      rw [hx', hy']
      exact recovered_of_visit t label hlabel i
    · obtain ⟨i, hi, hj⟩ := exists_visit_of_adjacentSides t hadj
      have hx' : x = ⟦(physicalContourEdgeFlip t i, false)⟧ :=
        (physicalSuccessorVertexEquiv t label hlabel).injective
          (hx.trans (congrArg some ((physicalContourEdgeFlip_start_eq_end t i).trans hj)).symm)
      have hy' : y = ⟦(i, false)⟧ :=
        (physicalSuccessorVertexEquiv t label hlabel).injective (hy.trans (congrArg some hi).symm)
      rw [hx', hy']
      obtain ⟨a, b, hab, hface, ha, hb⟩ := recovered_of_visit t label hlabel i
      exact ⟨b, a, hab.symm, hface.symm, hb, ha⟩

/-- Distances to the distinguished vertex recover all original labels relative
to any fixed old vertex, in particular relative to the original root leaf. -/
theorem physicalSuccessor_distinguishedDistance_sub (v w : Vertex (.inl t)) :
    ((C).contour.successorGraph.dist (some v) none : ℤ) -
      ((C).contour.successorGraph.dist (some w) none : ℤ) = label v - label w := by
  rw [(C).contour.successorGraph_dist_point, (C).contour.successorGraph_dist_point]
  change label v - (C).contour.minimum + 1 - (label w - (C).contour.minimum + 1) = _
  omega

end WP.V5.Brownian.BC
