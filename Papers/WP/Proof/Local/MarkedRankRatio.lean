import Papers.WP.Proof.Local.MarkedRankPhysical
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalPublishedHeight

/-! From physical branch lengths to label covariance. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder

theorem mean_pos : 0 < actualBlackMutantPhysicalLengthMean := by
  refine lt_of_le_of_ne mean_nonneg ?_
  intro h
  have he := originalOrdinaryPhysicalArityScale_mul_arityScale_eq_published
  have hz : originalOrdinaryPhysicalArityScale = 0 := by
    change actualBlackMutantPhysicalLengthMean / actualOrdinaryRightSiblingMean /
      Real.sqrt actualBCMarkedRedMean = 0
    rw [← h,zero_div,zero_div]
  rw [hz,zero_mul] at he
  exact originalBCContourHeightScale_pos.ne he

def varianceRatio : ℝ := sigmaSq / actualBlackMutantPhysicalLengthMean

theorem varianceRatio_nonneg : 0 ≤ varianceRatio :=
  div_nonneg ENNReal.toReal_nonneg mean_nonneg

variable {J : Type} [Fintype J]

def rankWeight (b : J → ℝ) (N : ℕ) (j : J) := b j / ((N : ℝ) + 1) ^ ((1 : ℝ)/4)

theorem rankWeight_bound (b : J → ℝ) {N : ℕ} (h : 0 < N) :
    normSum (rankWeight b N) ≤ normSum b / (N : ℝ) ^ ((1 : ℝ) / 4) := by
  unfold normSum rankWeight
  simp_rw [abs_div,abs_of_pos (by positivity : 0 < ((N : ℝ) + 1) ^ ((1 : ℝ)/4))]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_left (normSum_nonneg b) (by positivity)
    (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))

omit [Fintype J] in
theorem rankWeight_product (b : J → ℝ) (N : ℕ) (j k : J) :
    rankWeight b N j * rankWeight b N k = b j * b k / Real.sqrt ((N : ℝ) + 1) := by
  unfold rankWeight
  rw [div_mul_div_comm,← Real.rpow_add (by positivity),Real.sqrt_eq_rpow]
  norm_num

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
