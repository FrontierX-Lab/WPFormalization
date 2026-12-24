import Papers.WP.Proof.Local.MarkedGapSpan
import Papers.WP.Proof.Local.MarkedPairEstimate

/-! Bound a whole arm from above using the mesh modulus. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def branchConstant (Q L : ℝ) :=
  (Q * (65 * L) + 2 + actualOrdinaryRightSiblingMean) / actualOrdinaryRightSiblingMean

theorem branch_mesh_bound {K Q L : ℝ} {N k : ℕ} {t : FiniteTree}
    (ht : t ∈ treeGood K N) (hL : 0 ≤ L)
    (hQ : Real.sqrt (ordinaryMarkedWordReadout t).length ≤ Q * Real.sqrt N)
    (hf : originalOrdinaryTreeArityPath t ∈ actualMarkedArityMeshBounded L)
    {i j : ℕ} (hi : i < (ordinaryMarkedWordReadout t).length)
    (hj : j < (ordinaryMarkedWordReadout t).length) (hk : 32 ^ k ≤ N)
    (h : closeRanks (ordinaryMarkedWordReadout t) k i j) :
    armLength (ordinaryMarkedWordReadout t) i j ≤ branchConstant Q L * meshRadius N k ^ 2 := by
  have hm := actualOrdinaryRightSiblingMean_pos
  have h₀ := (arity_span hi hj h hL hf).trans (mul_le_mul_of_nonneg_right hQ (by positivity))
  have hs := mesh_slack hk
  have h₁ := one_le_pow₀ (meshRadius_one_le hk) (n := 2)
  rw [branchConstant,div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm]
  refine (branch_grid_gap ht hi hj).trans ?_
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (h₀.trans (by rw [meshRadius_sq]; exact le_of_eq (by ring)))
    (mul_le_mul_of_nonneg_left hs (by norm_num))) (le_mul_of_one_le_right hm.le h₁)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
