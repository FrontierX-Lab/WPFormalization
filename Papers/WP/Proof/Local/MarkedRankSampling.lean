import Papers.WP.Proof.Local.MarkedRankEquicontinuity

/-! Sampled labels at rank times and nearby points of the unit interval. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def rankSample (N : ℕ) (t : FiniteTree) (x : I) : ℝ :=
  rankValue N t (index (ordinaryMarkedWordReadout t) x)

theorem rankControl.sample {N : ℕ} {η ε : ℝ} {t : FiniteTree}
    (h : rankControl N η ε t) (hw : N ≤ (ordinaryMarkedWordReadout t).length)
    (hn : 0 < N) (hs : 1 / (N : ℝ) ≤ η / 4) {x : I} {i : ℕ}
    (hi : i < (ordinaryMarkedWordReadout t).length)
    (hx : dist (rankTime (ordinaryMarkedWordReadout t) i) x ≤ η / 2) :
    |rankValue N t i - rankSample N t x| ≤ ε := by
  have he := (index_close (hn.trans_le hw) x).trans
    ((one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hw)).trans hs)
  refine h _ _ hi (index_lt (hn.trans_le hw) x) ((dist_triangle_right _ _ x).trans ?_)
  linarith [dist_nonneg (x := rankTime (ordinaryMarkedWordReadout t) i) (y := x)]

theorem rankControl.oscillation {N : ℕ} {η ε : ℝ} {t : FiniteTree}
    (h : rankControl N η ε t) (hw : N ≤ (ordinaryMarkedWordReadout t).length)
    (hn : 0 < N) (hs : 1 / (N : ℝ) ≤ η / 4) {x y : I}
    (hx : dist x y ≤ η / 4) :
    |rankSample N t x - rankSample N t y| ≤ ε := by
  refine h.sample hw hn hs (index_lt (hn.trans_le hw) x) ((dist_triangle _ x y).trans ?_)
  have he := (index_close (hn.trans_le hw) x).trans
    ((one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hw)).trans hs)
  linarith

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
