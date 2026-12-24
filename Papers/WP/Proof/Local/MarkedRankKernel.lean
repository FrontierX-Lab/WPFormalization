import Papers.WP.Proof.Local.MarkedRankConversion

/-! Controlling physical covariances through the arity path. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

def physicalKernel (N : ℕ) (t : FiniteTree) (x y : I) : ℝ :=
  let w := ordinaryMarkedWordReadout t
  actualBlackMutantPhysicalLengthMean *
    (overlap w (index w x) (index w y) / Real.sqrt ((N : ℝ) + 1))

theorem kernel_conversion {N : ℕ} (hn : 0 < N) (t : FiniteTree) (x y : I) :
    let w := ordinaryMarkedWordReadout t
    physicalKernel N t x y = actualBlackMutantPhysicalLengthMean * leafFactor N *
      scaledOverlap N t (index w x) (index w y) := by
  intro w
  have hr : 0 < Real.sqrt N := by positivity
  unfold physicalKernel leafFactor scaledOverlap
  dsimp only
  field_simp
  rfl

theorem kernel_bound {N : ℕ} (hn : 0 < N) (t : FiniteTree)
    (hw : N ≤ (ordinaryMarkedWordReadout t).length)
    {a : ℝ} (hd : t ∉ discrepancy N a)
    (hp : dist (wordScale N (ordinaryMarkedWordReadout t) • originalOrdinaryTreeArityPath t)
      (originalOrdinaryPhysicalArityScale • originalOrdinaryTreeArityPath t) ≤ a)
    (x y : I) (hs : |sampledMin (ordinaryMarkedWordReadout t) x y
      (originalOrdinaryTreeArityPath t) - intervalMin x y (originalOrdinaryTreeArityPath t)| ≤ a) :
    |physicalKernel N t x y - originalOrdinaryPhysicalArityScale *
      intervalMin x y (originalOrdinaryTreeArityPath t)| ≤
        (actualBlackMutantPhysicalLengthMean + 1 + originalOrdinaryPhysicalArityScale) * a := by
  let w := ordinaryMarkedWordReadout t
  let f := originalOrdinaryTreeArityPath t
  let c := originalOrdinaryPhysicalArityScale
  let L := actualBlackMutantPhysicalLengthMean
  have hlen := hn.trans_le hw
  have h1 : |physicalKernel N t x y - sampledMin w x y (wordScale N w • f)| ≤ L * a := by
    rw [kernel_conversion hn,min_conversion hn,← mul_sub,abs_mul,
      abs_of_nonneg (mul_nonneg mean_nonneg (leafFactor_bounds N).1),abs_sub_comm]
    refine mul_le_mul (mul_le_of_le_one_right mean_nonneg (leafFactor_bounds N).2)
      ?_ (abs_nonneg _) mean_nonneg
    exact le_of_not_gt fun h => hd ⟨_,index_lt hlen x,_,index_lt hlen y,h.le⟩
  have h2 := (sample_lip w x y _ _).trans hp
  rw [sampledMin_smul w x y _ rankScale_nonneg] at h2
  have h3 : |c * sampledMin w x y f - c * intervalMin x y f| ≤ c * a := by
    rw [← mul_sub,abs_mul,abs_of_nonneg rankScale_nonneg]
    exact mul_le_mul_of_nonneg_left hs rankScale_nonneg
  rw [add_mul,add_mul,one_mul]
  exact (abs_sub_le _ _ _).trans
    (add_le_add ((abs_sub_le _ _ _).trans (add_le_add h1 h2)) h3)
end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
