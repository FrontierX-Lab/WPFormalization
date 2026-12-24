import Papers.WP.Proof.Local.MarkedBlockClock

/-! Both arms are short when the arity walk starts and ends at its minimum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def shortConstant (K : ℝ) := max (radiusConstant K)
  ((2 + actualOrdinaryRightSiblingMean) / actualOrdinaryRightSiblingMean)

def atMinimum (t : FiniteTree) (i j : ℕ) :=
  grid t i ≤ gridMinimum t i j ∧ grid t j ≤ gridMinimum t j i

theorem arm_minimum {K : ℝ} {N : ℕ} {t : FiniteTree} (ht : t ∈ treeGood K N) (hn : 0 < N)
    {i j : ℕ} (hi : i < (ordinaryMarkedWordReadout t).length)
    (hj : j < (ordinaryMarkedWordReadout t).length) (h : grid t i ≤ gridMinimum t i j) :
    armLength (ordinaryMarkedWordReadout t) i j ≤
      shortConstant K * meshRadius N (meshDepth N) ^ 2 := by
  have hm := actualOrdinaryRightSiblingMean_pos
  have hk := Nat.pow_log_le_self 32 hn.ne'
  have h₁ := one_le_pow₀ (meshRadius_one_le hk) (n := 2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
  refine (branch_grid_gap ht hi hj).trans ?_
  rw [add_mul]
  exact add_le_add ((add_le_of_nonpos_left (sub_nonpos.mpr h)).trans
    (mul_le_mul_of_nonneg_left (mesh_slack hk) (by norm_num))) (le_mul_of_one_le_right hm.le h₁)

def shortEvent (N i j : ℕ) (v : ℝ) : Set FiniteTree :=
  {t | i < (ordinaryMarkedWordReadout t).length ∧
    j < (ordinaryMarkedWordReadout t).length ∧ atMinimum t i j ∧
    v ≤ |rankValue N t i - rankValue N t j|}

theorem shortEvent_tail {K v : ℝ} {N : ℕ} (hK : 0 ≤ K) (hn : 0 < N)
    (i j : ℕ) (hv : 0 < v) :
    ChildLaw.conditionedChild N (treeGood K N ∩ shortEvent N i j v) ≤
      ENNReal.ofReal (pairConstant (shortConstant K) * (1/2:ℝ)^(12 * meshDepth N) / v^24) := by
  let G := treeGood K N ∩ {t | i < (ordinaryMarkedWordReadout t).length ∧
    j < (ordinaryMarkedWordReadout t).length ∧ atMinimum t i j}
  have he := fixedLeaf_mesh_pair (Nat.pow_log_le_self 32 hn.ne') hK
    (show radiusConstant K ≤ shortConstant K from le_max_left _ _) (fun _ => i) (fun _ => j)
    (G := G) (fun _ ht => ⟨ht.1.1,arm_minimum ht.1 hn ht.2.1 ht.2.2.1 ht.2.2.2.1,
      arm_minimum ht.1 hn ht.2.2.1 ht.2.1 ht.2.2.2.2⟩) v hv
  refine le_trans (measure_mono ?_) he
  rintro t ⟨ht,hi,hj,ha,hb⟩
  refine ⟨⟨ht,hi,hj,ha⟩,?_⟩
  simpa only [rankValue, ← mul_sub, rankGap, Set.mem_ofPred_eq] using hb

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
