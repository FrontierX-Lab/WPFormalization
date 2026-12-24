import Papers.WP.Proof.Local.MarkedVisitEvent

/-! Equicontinuity at physical visit times includes all the returning edges. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def visitValue (N : ℕ) (t : FiniteTree) (i : Fin (finiteContourEdgeVisits t).length) :=
  physicalValue N t ((finiteContourEdgeVisits t).get i).1

theorem visit_near_sample {t : FiniteTree} {N : ℕ} {r v : ℝ} (h : t ∈ visitGood N r v)
    (i : Fin (finiteContourEdgeVisits t).length) (x : I)
    (hi : dist (physicalVisitEndTime t i) x ≤ r) :
    |visitValue N t i - rankSample N t x| ≤ v + v :=
  (abs_sub_le _ _ _).trans (add_le_add (h.2.1 i) (h.2.2 _ _ hi))

theorem visit_pair_bound {t : FiniteTree} {N : ℕ} {r v : ℝ} (h : t ∈ visitGood N r v)
    (i j : Fin (finiteContourEdgeVisits t).length)
    (hi : dist (physicalVisitEndTime t i) (physicalVisitEndTime t j) ≤ r) :
    |visitValue N t i - visitValue N t j| ≤ v + v + v := by
  have hh := h.2.1 j
  rw [abs_sub_comm] at hh
  exact (abs_sub_le _ _ _).trans (add_le_add (visit_near_sample h i _ hi) hh)

theorem original_child_visit_modulus {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop, ChildLaw.conditionedChild N
      {t | ∃ i j : Fin (finiteContourEdgeVisits t).length,
        dist (physicalVisitEndTime t i) (physicalVisitEndTime t j) ≤ r ∧
          ε ≤ |visitValue N t i - visitValue N t j|} ≤ ENNReal.ofReal δ := by
  obtain ⟨r,hr,h⟩ := original_child_visit_high hδ (show 0 < ε / 4 by positivity)
  refine ⟨r,hr,?_⟩
  filter_upwards [h] with N hn
  refine (measure_mono ?_).trans hn
  rintro t ⟨i,j,hij,he⟩ ht
  linarith [visit_pair_bound ht i j hij]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
