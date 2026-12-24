import Papers.WP.Proof.Local.MarkedSpatialIndex

/-! Comparison of the shared prefix with the interval minimum of the
actual arity walk on its native grid. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def rankTime (w : Word) (i : ℕ) : I :=
  actualMarkedBridgeArityGridTime (min_le_right i w.length)

def grid (t : FiniteTree) (i : ℕ) : ℝ :=
  let w := ordinaryMarkedWordReadout t
  Real.sqrt w.length * originalOrdinaryTreeArityPath t (rankTime w i)

def siblingControl (u : OrdinaryExplorationTree) (a : ℝ) : Prop :=
  ∀ q ∈ actualOrdinaryRightSiblingPaths u,
    |(q.sum : ℝ) - actualOrdinaryRightSiblingMean * (q.length : ℝ)| ≤ a

theorem grid_ladder_bound (u : OrdinaryExplorationTree) (i : ℕ)
    (hi : i < (ordinaryMarkedWordReadout u.val.val).length) (a : ℝ)
    (h : siblingControl u a) :
    |grid u.val.val i - actualOrdinaryRightSiblingMean *
      ordinaryArityLadderCount ((ordinaryMarkedWordReadout u.val.val).map Prod.fst) i| ≤ a := by
  obtain ⟨q,hq,hgrid,hl⟩ := originalOrdinaryTreeArityPath_grid_ancestry u i hi
  have hq' : q ∈ actualOrdinaryRightSiblingPaths u := by
    obtain ⟨hh,he⟩ := List.getElem?_eq_some_iff.mp hq
    rw [← he]
    exact List.getElem_mem hh
  have he : rankTime (ordinaryMarkedWordReadout u.val.val) i =
      actualMarkedBridgeArityGridTime hi.le := by
    apply Subtype.ext
    change ((min i _ : ℕ) : ℝ) / _ = _
    rw [min_eq_left hi.le]
    rfl
  have hs : 0 < Real.sqrt (ordinaryMarkedWordReadout u.val.val).length :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi))
  dsimp only [grid]
  rw [he,hgrid,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul,← hl]
  exact h q hq'

def gridMinimum (t : FiniteTree) (i k : ℕ) : ℝ :=
  (Finset.Icc (min i k) (max i k)).inf'
    (Finset.nonempty_Icc.mpr min_le_max) (grid t)

def overlap (w : Word) (i k : ℕ) := shared (ranked w i) (ranked w k)

theorem grid_overlap_ordered (u : OrdinaryExplorationTree) (s : MarkedSpatialShape)
    (hs : s.code = ordinaryMarkedWordReadout u.val.val)
    (i k : ℕ) (hik : i ≤ k) (hk : k < (ordinaryMarkedWordReadout u.val.val).length)
    (a : ℝ) (h : siblingControl u a) :
    |gridMinimum u.val.val i k - actualOrdinaryRightSiblingMean *
      overlap (ordinaryMarkedWordReadout u.val.val) i k| ≤ a + actualOrdinaryRightSiblingMean := by
  have hk' : k < s.cylinder.rankPaths.length := by
    rw [s.actual_rank_length u hs.symm,hs]; exact hk
  have hi' : i < s.cylinder.rankPaths.length := by omega
  obtain ⟨hlo,j,hij,hjk,hup⟩ := s.actual_ladder_interval u hs.symm i k hik hk'
  let L := shared s.cylinder.rankPaths[i] s.cylinder.rankPaths[k]
  let H := ordinaryArityLadderCount (s.code.map Prod.fst)
  let M := actualOrdinaryRightSiblingMean
  have hm : 0 < M := actualOrdinaryRightSiblingMean_pos
  have hh (l : ℕ) (hl : l ≤ k) : |grid u.val.val l - M * H l| ≤ a := by
    unfold H
    rw [hs]
    exact grid_ladder_bound u l (by omega) a h
  have he : overlap (ordinaryMarkedWordReadout u.val.val) i k = L := by
    rw [overlap,← hs,ranked_code,ranked_code,List.getElem?_eq_getElem hi',
      List.getElem?_eq_getElem hk']
    rfl
  rw [he,gridMinimum]
  simp only [min_eq_left hik,max_eq_right hik]
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le]
    apply Finset.le_inf'
    intro l hl
    obtain ⟨hil,hlk⟩ := Finset.mem_Icc.mp hl
    have hl' : (L : ℝ) ≤ H l := Nat.cast_le.mpr (hlo l hil hlk)
    have hl'' := mul_le_mul_of_nonneg_left hl' hm.le
    change -(a + M) + M * L ≤ grid u.val.val l
    linarith [(abs_le.mp (hh l hlk)).1]
  · rw [sub_le_iff_le_add]
    refine (Finset.inf'_le (grid u.val.val) (Finset.mem_Icc.mpr ⟨hij,hjk⟩)).trans ?_
    have hj' : (H j : ℝ) ≤ L + (1 : ℝ) := by exact_mod_cast hup
    have hj'' := mul_le_mul_of_nonneg_left hj' hm.le
    change grid u.val.val j ≤ a + M + M * L
    linarith [(abs_le.mp (hh j hjk)).2]

theorem grid_overlap (u : OrdinaryExplorationTree) (s : MarkedSpatialShape)
    (hs : s.code = ordinaryMarkedWordReadout u.val.val)
    (i k : ℕ) (hi : i < (ordinaryMarkedWordReadout u.val.val).length)
    (hk : k < (ordinaryMarkedWordReadout u.val.val).length) (a : ℝ)
    (h : siblingControl u a) :
    |gridMinimum u.val.val i k - actualOrdinaryRightSiblingMean *
      overlap (ordinaryMarkedWordReadout u.val.val) i k| ≤ a + actualOrdinaryRightSiblingMean := by
  rcases le_total i k with hle|hle
  · exact grid_overlap_ordered u s hs i k hle hk a h
  · have hg : gridMinimum u.val.val i k = gridMinimum u.val.val k i := by
      simp only [gridMinimum,min_comm i k,max_comm i k]
    rw [hg,overlap,shared_comm]
    exact grid_overlap_ordered u s hs k i hle hi a h

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
