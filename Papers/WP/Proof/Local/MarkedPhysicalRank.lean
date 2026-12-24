import Papers.WP.Proof.Local.MarkedExitLabel
import Papers.WP.Proof.Local.MarkedRankOscillation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalContourWeakLimit

/-! Identify the actual spatial label and the two ranks belonging to a contour address. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def physicalValue (N : ℕ) (t : FiniteTree) (p : List Bool) :=
  (N : ℝ) ^ (-(1 / 4 : ℝ)) * ((trace (.inl t) p).map Prod.snd).getD 0

theorem physicalValue_eq (N : ℕ) (t : OrdinaryExplorationTree)
    {i : ℕ} {p : List (List Bool)} (hp : (actualOrdinaryPreorderPortPaths t)[i]? = some p) :
    physicalValue N t.val.val p.flatten = rankValue N t.val.val i := by
  have hh := congrArg (fun l : List ℝ => l[i]?)
    (ordinarySpatialPreorder_labels_eq_physicalTrace t 0 0)
  simp only [List.getElem?_map,hp,Option.map_some,zero_add] at hh
  rw [rankValue,ordinarySpatialCoordinates_eq_preorder]
  simp only [hh,physicalValue, Option.getD_some]

theorem port_rank_lt (t : OrdinaryExplorationTree) {i : ℕ} {p : List (List Bool)}
    (hp : (actualOrdinaryPreorderPortPaths t)[i]? = some p) :
    i < (ordinaryMarkedWordReadout t.val.val).length := by
  obtain ⟨u,b,c,_,hb,he⟩ := actualOrdinaryPreorderPortPaths_subtree_marked_block t i p hp
  have hp : 0 < (ordinaryMarkedWordReadout u.val.val).length := by
    rw [ordinaryMarkedWordReadout_eq_throughRoot, ordinaryMarkedForestWords]
    simp
  rw [he,List.length_append,List.length_append]
  omega

theorem rankTime_of_succ {w : Word} {N j : ℕ} (hw : N ≤ w.length) (hn : 0 < N)
    (hj : j < w.length) :
    |(rankTime w j : ℝ) - ((j + 1 : ℕ) : ℝ) / w.length| ≤ 1 / (N:ℝ) := by
  rw [rankTime_val _ _ hj.le,← sub_div,Nat.cast_succ,sub_add_cancel_left,
    abs_div,abs_neg,abs_one,abs_of_nonneg (Nat.cast_nonneg _)]
  exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hw)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
