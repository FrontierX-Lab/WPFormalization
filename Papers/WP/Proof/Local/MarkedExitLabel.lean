import Papers.WP.Proof.Local.MarkedExitGrid

/-! Spatial labels agree at subtree entrance and final preorder rank up to the uniform error. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem last_at_minimum (t : FiniteTree) (u : OrdinaryExplorationTree) {b c : Word}
    (h : ordinaryMarkedWordReadout t = b ++ ordinaryMarkedWordReadout u.val.val ++ c)
    {j : ℕ} (hj : j + 1 = (ordinaryMarkedWordReadout u.val.val).length) :
    atMinimum t b.length (b.length + j) := by
  have he := (grid_block t u h (show j < _ by omega)).2 hj
  have hm : grid t b.length ≤ gridMinimum t b.length (b.length + j) := by
    apply Finset.le_inf'
    intro r hr
    rw [Finset.mem_Icc,min_eq_left (Nat.le_add_right _ _),
      max_eq_right (Nat.le_add_right _ _)] at hr
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hr.1
    exact (grid_block t u h (show i < _ by omega)).1
  refine ⟨hm,?_⟩
  rw [he]
  simp only [gridMinimum, min_comm (b.length + j), max_comm (b.length + j)]
  exact hm

theorem minimumControl.exitLabel {N : ℕ} {v : ℝ} {t : FiniteTree}
    (hc : minimumControl N v t) (u : OrdinaryExplorationTree) {b c : Word}
    (h : ordinaryMarkedWordReadout t = b ++ ordinaryMarkedWordReadout u.val.val ++ c) :
    ∃ j : ℕ, j + 1 = b.length + (ordinaryMarkedWordReadout u.val.val).length ∧
      j < (ordinaryMarkedWordReadout t).length ∧
      |rankValue N t b.length - rankValue N t j| ≤ v := by
  have hp : 0 < (ordinaryMarkedWordReadout u.val.val).length := by
    rw [ordinaryMarkedWordReadout_eq_throughRoot, ordinaryMarkedForestWords]
    simp
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hj : b.length + i < (ordinaryMarkedWordReadout t).length := by
    rw [h,List.length_append,List.length_append]
    omega
  exact ⟨b.length + i,by omega,hj,hc _ _ ((Nat.le_add_right _ _).trans_lt hj) hj
    (last_at_minimum t u h hi.symm)⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
