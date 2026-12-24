import Papers.WP.Proof.Local.MarkedPairMesh

/-! Leaf-conditioned mesh inequality with word-dependent observations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter Set
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

def radiusConstant (K : ℝ) := max (1 + K * momentConst 1) (1 + K * momentConst 23)

theorem mesh_slack_bound {N k : ℕ} (hk : 32 ^ k ≤ N) {L K : ℝ}
    (hK : 0 ≤ K) (hL : radiusConstant K ≤ L) :
    momentSlack K N 1 ≤ L * meshRadius N k ^ 2 ∧
      momentSlack K N 23 ≤ L * meshRadius N k ^ 2 := by
  have hL' := max_le_iff.mp hL
  have h₀ : 0 ≤ L := (add_nonneg zero_le_one
    (mul_nonneg hK (momentConst_nonneg _))).trans hL'.1
  exact ⟨mul_le_mul hL'.1 (mesh_slack hk) (by positivity) h₀,
    mul_le_mul hL'.2 (mesh_slack hk) (by positivity) h₀⟩

theorem fixedLeaf_mesh_pair {N k : ℕ} (hk : 32 ^ k ≤ N) {L K : ℝ}
    (hK : 0 ≤ K) (hL : radiusConstant K ≤ L)
    (i j : Word → ℕ) {G : Set FiniteTree}
    (hG : ∀ t ∈ G, let w := ordinaryMarkedWordReadout t
      w ∈ momentGood K N ∧
        armLength w (i w) (j w) ≤ L * meshRadius N k ^ 2 ∧
        armLength w (j w) (i w) ≤ L * meshRadius N k ^ 2)
    (v : ℝ) (hv : 0 < v) :
    ChildLaw.conditionedChild N
      (G ∩ {t | v ≤ |(N : ℝ) ^ (-(1 / 4 : ℝ)) * rankGap i j t|}) ≤
      ENNReal.ofReal (pairConstant L * (1/2:ℝ)^(12*k) / v^24) := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hk
  obtain ⟨ha,hb⟩ := mesh_slack_bound hk hK hL
  rw [← mesh_rate L k hv]
  refine (measure_mono ?_).trans
    (pair_tail_leaf (D := rankCeiling K N) hn (meshRadius_one_le hk) ha hb
      (by positivity) i j (G := G) ?_)
  · exact fun t ht => ⟨ht.1,mesh_threshold hk v _ ht.2⟩
  intro t ht
  obtain ⟨hw,h₁,h₂⟩ := hG t ht
  exact good_to_pairGood hw _ i j h₁ h₂

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
