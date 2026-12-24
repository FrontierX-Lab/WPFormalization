import Papers.WP.Proof.Local.MarkedVisitStart

/-! The end time of a visit is close to its preceding patch boundary. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem visit_end_near {N : ℕ} (hn : 0 < N) {t : FiniteTree} (hl : t.1.numLeaves = N)
    {b : ℕ} (i : Fin (finiteContourEdgeVisits t).length) (hb : b ≤ i.val)
    (hd : (i.val : ℝ) - b ≤ patchRadius N) :
    |((b : ℝ) + 1) / (finiteContourEdgeVisits t).length - (physicalVisitEndTime t i : ℝ)| ≤
      patchRadius N / (N : ℝ) := by
  have hw : (N : ℝ) ≤ (finiteContourEdgeVisits t).length := by
    exact_mod_cast (show N ≤ (finiteContourEdgeVisits t).length by
      rw [finiteContourEdgeVisits_length,hl]; omega)
  have hp : 0 < (N : ℝ) := by positivity
  have he := (sub_nonneg.mpr (Nat.cast_le.mpr hb : (b : ℝ) ≤ i.val))
  rw [physicalVisitEndTime,abs_sub_comm]
  simp only [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_nonneg he,
    abs_of_nonneg (hp.le.trans hw)]
  exact (div_le_div_of_nonneg_right hd (hp.le.trans hw)).trans
    (div_le_div_of_nonneg_left (he.trans hd) hp hw)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
