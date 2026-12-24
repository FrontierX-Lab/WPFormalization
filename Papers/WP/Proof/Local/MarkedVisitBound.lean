import Papers.WP.Proof.Local.MarkedVisitDecay

/-! Signed labels on a short physical segment stay close to the first visit. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem list_chain_bound {l : List ℝ} {K : ℝ} (h : l.IsChain (fun x y => |x - y| ≤ K))
    (b d : ℕ) (hi : b + d < l.length) :
    |l[b + d] - l[b]| ≤ d * K := by
  induction d with
  | zero => simp
  | succ d ih =>
    have he := h.getElem (b + d) hi
    rw [abs_sub_comm] at he
    refine (abs_sub_le _ _ _).trans ((add_le_add he (ih (by omega))).trans ?_)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]

theorem visit_change {N : ℕ} (hn : 0 < N) {t : FiniteTree}
    (ht : t ∉ originalContourSmallAngleEvent (visitCut N))
    {i b : ℕ} {p q : List Bool × Bool}
    (hi : (finiteContourEdgeVisits t)[i]? = some p)
    (hb : (finiteContourEdgeVisits t)[b]? = some q)
    (hle : b ≤ i) (hd : (i : ℝ) - b ≤ patchRadius N) :
    |physicalValue N t p.1 - physicalValue N t q.1| ≤
      (N : ℝ) ^ (-(1 / 4 : ℝ)) * (patchRadius N * visitJump N) := by
  have hc := actual_contour_consecutive_signed_labels_le_log _ (visitCut_pos hn) t
    (visitCut_le hn) ht
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hh : b + d < (finiteContourSignedVisitLabels t).length := by
    rw [finiteContourSignedVisitLabels,List.length_map]
    exact (List.getElem?_eq_some_iff.mp hi).1
  have he := list_chain_bound hc b d hh
  unfold finiteContourSignedVisitLabels at he
  rw [List.getElem_map,List.getElem_map,(List.getElem?_eq_some_iff.mp hi).2,
    (List.getElem?_eq_some_iff.mp hb).2] at he
  rw [Nat.cast_add,add_sub_cancel_left] at hd
  rw [physicalValue,physicalValue,← mul_sub,abs_mul,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right hd (visitJump_pos_le hn).1)) (by positivity)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
