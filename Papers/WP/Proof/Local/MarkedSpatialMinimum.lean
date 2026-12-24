import Papers.WP.Proof.Local.MarkedSpatialDepth
import Papers.WP.Proof.Local.MarkedSpatialOrder

/-! Discrete interval minima recover the covariance depth up to one edge. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot OrdinarySpatialCylinder

theorem shared_le_between (s : MarkedSpatialShape)
    (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < s.cylinder.rankPaths.length) :
    shared s.cylinder.rankPaths[i] s.cylinder.rankPaths[k] ≤
      s.cylinder.rankPaths[j].length := by
  rcases hij.eq_or_lt with rfl|hij
  · exact shared_left _ _
  rcases hjk.eq_or_lt with rfl|hjk
  · rw [shared_comm]
    exact shared_left _ _
  have h := List.pairwise_iff_getElem.mp s.ordered_paths
  exact shared_middle (h i j (by omega) (by omega) hij) (h j k (by omega) hk hjk)

theorem exists_short_between (s : MarkedSpatialShape)
    (i k : ℕ) (hik : i ≤ k) (hk : k < s.cylinder.rankPaths.length) :
    ∃ j : ℕ, ∃ hj : j < s.cylinder.rankPaths.length, i ≤ j ∧ j ≤ k ∧
      s.cylinder.rankPaths[j].length ≤
        shared s.cylinder.rankPaths[i] s.cylinder.rankPaths[k] + 1 := by
  induction k, hik using Nat.le_induction with
  | base => exact ⟨i,hk,le_rfl,le_rfl,by rw [shared_refl]; omega⟩
  | succ k hk' ih =>
    have hl : k < s.cylinder.rankPaths.length := by omega
    obtain ⟨j,hj,hij,hjk,hs⟩ := ih hl
    have hu := List.isChain_iff_getElem.mp s.chain_paths k hk
    unfold nextAddr at hu
    have ht := shared_triangle s.cylinder.rankPaths[i] s.cylinder.rankPaths[k]
      s.cylinder.rankPaths[k+1]
    by_cases hh : shared s.cylinder.rankPaths[i] s.cylinder.rankPaths[k] ≤
        shared s.cylinder.rankPaths[k] s.cylinder.rankPaths[k+1]
    · rw [min_eq_left hh] at ht
      exact ⟨j,hj,hij,by omega,hs.trans (Nat.succ_le_succ ht)⟩
    · rw [min_eq_right (le_of_not_ge hh)] at ht
      exact ⟨k+1,hk,by omega,le_rfl,hu.trans (Nat.succ_le_succ ht)⟩

theorem actual_rank_length (s : MarkedSpatialShape) (t : OrdinaryExplorationTree)
    (h : ordinaryMarkedWordReadout t.val.val = s.code) :
    s.cylinder.rankPaths.length = s.code.length := by
  rw [← List.length_map (f := List.length),s.actual_rank_depths t h,
    (actualOrdinaryPreorderDepthWord_ladder t).1,← ordinaryMarkedWordReadout_map_fst,h,
    List.length_map]

theorem actual_rank_ladder (s : MarkedSpatialShape) (t : OrdinaryExplorationTree)
    (h : ordinaryMarkedWordReadout t.val.val = s.code) (i : ℕ)
    (hi : i < s.cylinder.rankPaths.length) :
    s.cylinder.rankPaths[i].length = ordinaryArityLadderCount (s.code.map Prod.fst) i := by
  have h' : i < (ordinaryMarkedWordReadout t.val.val).length := by
    rw [h,← s.actual_rank_length t h]
    exact hi
  have hh := actualOrdinaryMarkedWordReadout_preorder_height t i h'
  rw [← s.actual_rank_depths t h,List.getElem?_map,List.getElem?_eq_getElem hi,h] at hh
  exact Option.some.inj hh

theorem actual_ladder_interval (s : MarkedSpatialShape) (t : OrdinaryExplorationTree)
    (h : ordinaryMarkedWordReadout t.val.val = s.code)
    (i k : ℕ) (hik : i ≤ k) (hk : k < s.cylinder.rankPaths.length) :
    let L := shared s.cylinder.rankPaths[i] s.cylinder.rankPaths[k]
    let H := ordinaryArityLadderCount (s.code.map Prod.fst)
    (∀ j, i ≤ j → j ≤ k → L ≤ H j) ∧
      ∃ j, i ≤ j ∧ j ≤ k ∧ H j ≤ L + 1 := by
  constructor
  · intro j hij hjk
    rw [← s.actual_rank_ladder t h j (by omega)]
    exact s.shared_le_between i j k hij hjk hk
  · obtain ⟨j,hj,hij,hjk,he⟩ := s.exists_short_between i k hik hk
    refine ⟨j,hij,hjk,?_⟩
    rw [← s.actual_rank_ladder t h j hj]
    exact he

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
