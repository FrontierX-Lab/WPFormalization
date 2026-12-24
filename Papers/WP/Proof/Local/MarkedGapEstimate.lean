import Papers.WP.Proof.Local.MarkedGapOscillation

/-! Uniform spatial tail estimates on the genuine mesh of valid ranks. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def meshGood (K Q L : ℝ) (N : ℕ) : Set FiniteTree :=
  {t | t ∈ treeGood K N ∧
    Real.sqrt (ordinaryMarkedWordReadout t).length ≤ Q * Real.sqrt N ∧
    originalOrdinaryTreeArityPath t ∈ actualMarkedArityMeshBounded L}

def meshConstant (K Q L : ℝ) := pairConstant (max (radiusConstant K) (branchConstant Q L))

theorem pair_estimate {K Q L : ℝ} {N k : ℕ}
    (hK : 0 ≤ K) (hL : 0 ≤ L) (hk : 32 ^ k ≤ N)
    (i j : Word → ℕ) {G : Set FiniteTree} (hg : G ⊆ meshGood K Q L N)
    (hi : ∀ t ∈ G, let w := ordinaryMarkedWordReadout t
      i w < w.length ∧ j w < w.length ∧ closeRanks w k (i w) (j w))
    (v : ℝ) (hv : 0 < v) :
    ChildLaw.conditionedChild N
      (G ∩ {t | v ≤ |(N : ℝ) ^ (-(1 / 4 : ℝ)) * rankGap i j t|}) ≤
      ENNReal.ofReal (meshConstant K Q L * (1/2:ℝ)^(12*k) / v^24) := by
  refine fixedLeaf_mesh_pair hk hK (le_max_left _ (branchConstant Q L)) i j ?_ v hv
  intro t ht
  obtain ⟨hg',hq,hf⟩ := hg ht
  obtain ⟨hi',hj',hh⟩ := hi t ht
  have hm := mul_le_mul_of_nonneg_right (le_max_right (radiusConstant K) (branchConstant Q L))
    (sq_nonneg (meshRadius N k))
  exact ⟨hg'.1,(branch_mesh_bound hg' hL hq hf hi' hj' hk hh).trans hm,
    (branch_mesh_bound hg' hL hq hf hj' hi' hk hh.symm).trans hm⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
