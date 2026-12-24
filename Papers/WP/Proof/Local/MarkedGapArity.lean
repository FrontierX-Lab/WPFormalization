import Papers.WP.Proof.Local.MarkedSiblingGood

/-! Compare an actual branch length to the arity walk on the full intervening interval. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

open OrdinarySpatialCylinder

theorem ranked_ladder (u : OrdinaryExplorationTree) (s : MarkedSpatialShape)
    (hs : s.code = ordinaryMarkedWordReadout u.val.val) (i : ℕ)
    (hi : i < (ordinaryMarkedWordReadout u.val.val).length) :
    (ranked (ordinaryMarkedWordReadout u.val.val) i).length =
      ordinaryArityLadderCount ((ordinaryMarkedWordReadout u.val.val).map Prod.fst) i := by
  have hi' : i < s.cylinder.rankPaths.length := by
    rw [s.actual_rank_length u hs.symm,hs]
    exact hi
  rw [← hs,ranked_code,List.getElem?_eq_getElem hi']
  exact s.actual_rank_ladder u hs.symm i hi'

theorem branch_grid_gap {K : ℝ} {N : ℕ} {t : FiniteTree} (ht : t ∈ treeGood K N)
    {i j : ℕ} (hi : i < (ordinaryMarkedWordReadout t).length)
    (hj : j < (ordinaryMarkedWordReadout t).length) :
    actualOrdinaryRightSiblingMean * armLength (ordinaryMarkedWordReadout t) i j ≤
      grid t i - gridMinimum t i j + 2 * (N:ℝ) ^ ((9:ℝ)/32) +
        actualOrdinaryRightSiblingMean := by
  obtain ⟨hw,u,rfl,hc⟩ := ht
  obtain ⟨s,hs,_,_,_⟩ := hw.1.1
  have hi' := (abs_le.mp (grid_ladder_bound u i hi _ hc)).1
  have hmin := (abs_le.mp (grid_overlap u s hs i j hi hj _ hc)).2
  unfold armLength
  rw [Nat.cast_sub (shared_left _ _),ranked_ladder u s hs i hi]
  unfold overlap at hmin
  linarith

theorem grid_oscillation {t : FiniteTree} {i j : ℕ} {A : ℝ}
    (h : ∀ q, min i j ≤ q → q ≤ max i j → |grid t i - grid t q| ≤ A) :
    grid t i - gridMinimum t i j ≤ A := by
  obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_Icc.mpr (min_le_max (a := i) (b := j))) (grid t)
  rw [gridMinimum,he]
  exact (abs_le.mp (h q (Finset.mem_Icc.mp hq).1 (Finset.mem_Icc.mp hq).2)).2

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
