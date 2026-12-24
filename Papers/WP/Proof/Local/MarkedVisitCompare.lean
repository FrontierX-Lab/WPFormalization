import Papers.WP.Proof.Local.MarkedVisitTime

/-! Compare every physical visit to the spatial process at its actual end time. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def visitControl (N : ℕ) (v : ℝ) (t : FiniteTree) : Prop :=
  ∀ i : Fin (finiteContourEdgeVisits t).length,
    |physicalValue N t ((finiteContourEdgeVisits t).get i).1 -
      rankSample N t (physicalVisitEndTime t i)| ≤ v

theorem visitCompare {N : ℕ} (hn : 0 < N) (t : OrdinaryExplorationTree)
    (hl : t.val.val.1.numLeaves = N) (hp : patchControl N t.val.val)
    (ht : t.val.val ∉ originalContourSmallAngleEvent (visitCut N)) {v r : ℝ}
    (hc : boundaryControl N r (v / 2) t.val.val)
    (he : (N : ℝ) ^ (-(1 / 4 : ℝ)) * (patchRadius N * visitJump N) ≤ v / 2)
    (hr : patchRadius N / (N : ℝ) ≤ r) : visitControl N v t.val.val := by
  intro i
  have hi : (finiteContourEdgeVisits t.val.val)[i.val]? =
      some ((finiteContourEdgeVisits t.val.val).get i) :=
    List.getElem?_eq_some_iff.mpr ⟨i.isLt,rfl⟩
  obtain ⟨p,hp',b,a,hb,hle,hd,hcase⟩ := visit_boundary_index t hp hi
  have h₁ := (visit_change hn ht hi hb hle hd).trans he
  have h₂ := (visit_end_near hn hl i hle hd).trans hr
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁
    (hc t rfl p hp' (physicalVisitEndTime t.val.val i) ?_)).trans (add_halves _).le)
  rcases hcase with rfl|rfl
  · exact Or.inl h₂
  exact Or.inr h₂

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
