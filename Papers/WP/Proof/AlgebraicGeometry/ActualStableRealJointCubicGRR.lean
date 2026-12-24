import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicAlternating
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicRelative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicTodd

/-! Integrated degree-nine terms of Mumford's formula on the genus-four atlas.
We compute the right hand side, without postulating an index theorem for this atlas. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open ComplexEtale ComplexEtale.Pieces Clutch

private theorem r : 2 < 2 * 3 + (0 + 2) := by decide

def nodeMoment (i j : ℕ) : ℝ := by
  let _ := actual_compact r
  exact Loop.pairing r (compactCover (comparisons r)) (loopPowers i j) +
    branchPair (j := 1) (by decide) i j + branchPair (j := 2) (by decide) i j +
    branchPair (j := 3) (by decide) i j

/-- The normalization with ordered branches covers each node twice. -/
def toddDegree : ℝ :=
  (Todd.line 10 : ℝ) * kappaNine +
    (∑ i ∈ Finset.range 9, (Todd.node i (8-i) : ℝ) * nodeMoment i (8-i)) / 2

theorem ordered_degree :
    ∑ i ∈ Finset.range 9, (-1 : ℝ) ^ i * nodeMoment i (8-i) = loopSum + sepSum := by
  simp only [nodeMoment,Loop.pairing_eq,mul_add,Finset.sum_add_distrib,
    sepSum,separatingTerms,add_assoc]
  rw [loop_sum_eq]
  refine congrArg (· + _) (Finset.sum_congr rfl ?_)
  intro i hi
  have h : i ≤ 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [loop_powers_eq,Nat.cast_sub h,Nat.cast_ofNat]

theorem todd_degree_eq :
    toddDegree = (nonLoop + altEight) / 95800320 := by
  have ht :
      (∑ i ∈ Finset.range 9, (Todd.node i (8-i) : ℝ) * nodeMoment i (8-i)) =
        (Todd.line 10 : ℝ) * (loopSum + sepSum) := by
    rw [← ordered_degree,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Todd.node_eight i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    push_cast
    ring
  rw [toddDegree,ht,Todd.line_ten,kappaNine_eq,loop_sum_eq,sep_sum_eq,nonLoop,altEight]
  push_cast
  ring

theorem todd_degree_defect :
    57480192 * toddDegree = geometricPsi 3 [4,4] - 607/1451520 := by
  rw [todd_degree_eq,nonLoop_zero,altEight_eq]
  ring

theorem degree_iff_four_four : toddDegree = 0 ↔ FourFour := by
  rw [todd_degree_eq,div_eq_zero_iff,or_iff_left (by norm_num),genus_four_degree_iff]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
