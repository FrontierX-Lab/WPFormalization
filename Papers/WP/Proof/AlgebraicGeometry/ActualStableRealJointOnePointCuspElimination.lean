import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointCuspDifference

/-! The two- and three-mark equations share the same three primitive integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

set_option maxHeartbeats 4000000 in
-- Expand the finite marking sums, check each permutation and normalize the coefficients.
theorem reductions (P : PsiTheory) :
    gap P [0,0,2,2,2,2,2] = 700 * gap P [2,2,2] ∧
    gap P [0,0,2,2,2,3] = 144 * gap P [2,3] + 38 * gap P [2,2,2] ∧
    gap P [0,0,2,2,4] = 30 * gap P [4] + 18 * gap P [2,3] + gap P [2,2,2] ∧
    gap P [0,0,2,3,3] = 26 * gap P [2,3] + 2 * gap P [2,2,2] ∧
    gap P [0,0,2,5] = 7 * gap P [4] + gap P [2,3] ∧
    gap P [0,0,3,4] = 3 * gap P [4] + 3 * gap P [2,3] ∧
    gap P [0,0,6] = gap P [4] ∧
    gap P [0,0,0,2,2,2,2,2,2] = 37800 * gap P [2,2,2] ∧
    gap P [0,0,0,2,2,2,2,3] = 4608 * gap P [2,3] + 1916 * gap P [2,2,2] ∧
    gap P [0,0,0,2,2,2,4] =
      630 * gap P [4] + 522 * gap P [2,3] + 59 * gap P [2,2,2] ∧
    gap P [0,0,0,2,2,3,3] = 652 * gap P [2,3] + 104 * gap P [2,2,2] ∧
    gap P [0,0,0,2,2,5] = 114 * gap P [4] + 30 * gap P [2,3] + gap P [2,2,2] ∧
    gap P [0,0,0,2,3,4] = 48 * gap P [4] + 62 * gap P [2,3] + 3 * gap P [2,2,2] ∧
    gap P [0,0,0,2,6] = 12 * gap P [4] + gap P [2,3] ∧
    gap P [0,0,0,3,3,3] = 78 * gap P [2,3] + 6 * gap P [2,2,2] ∧
    gap P [0,0,0,3,5] = 10 * gap P [4] + 4 * gap P [2,3] ∧
    gap P [0,0,0,4,4] = 6 * gap P [4] + 6 * gap P [2,3] ∧
    gap P [0,0,0,7] = gap P [4] := by
  have h1222 : gap P [1,2,2,2] = 5 * gap P [2,2,2] := by
    rw [gap_one]
    norm_num
  have h02222 : gap P [0,2,2,2,2] = 20 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [2,1,2,2] [1,2,2,2] (by decide)]
    rw [gap_perm P [2,2,1,2] [1,2,2,2] (by decide)]
    rw [gap_perm P [2,2,2,1] [1,2,2,2] (by decide)]
    rw [h1222]
    all_goals ring
  have h123 : gap P [1,2,3] = 4 * gap P [2,3] := by
    rw [gap_one]
    norm_num
  have h0223 : gap P [0,2,2,3] = 8 * gap P [2,3] + gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [2,1,3] [1,2,3] (by decide)]
    rw [h123]
    all_goals ring
  have h14 : gap P [1,4] = 3 * gap P [4] := by
    rw [gap_one]
    norm_num
  have h024 : gap P [0,2,4] = 3 * gap P [4] + gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [h14]
  have h033 : gap P [0,3,3] = 2 * gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [3,2] [2,3] (by decide)]
    all_goals ring
  have h05 : gap P [0,5] = gap P [4] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
  have h11222 : gap P [1,1,2,2,2] = 30 * gap P [2,2,2] := by
    rw [gap_one]
    norm_num
    rw [h1222]
    all_goals ring
  have h012222 : gap P [0,1,2,2,2,2] = 140 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [1,2,1,2,2] [1,1,2,2,2] (by decide)]
    rw [gap_perm P [1,2,2,1,2] [1,1,2,2,2] (by decide)]
    rw [gap_perm P [1,2,2,2,1] [1,1,2,2,2] (by decide)]
    rw [h02222]
    rw [h11222]
    all_goals ring
  have h0022222 : gap P [0,0,2,2,2,2,2] = 700 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,2,2,2,2,2] (by simp)]
    rw [gap_perm P [0,2,1,2,2,2] [0,1,2,2,2,2] (by decide)]
    rw [gap_perm P [0,2,2,1,2,2] [0,1,2,2,2,2] (by decide)]
    rw [gap_perm P [0,2,2,2,1,2] [0,1,2,2,2,2] (by decide)]
    rw [gap_perm P [0,2,2,2,2,1] [0,1,2,2,2,2] (by decide)]
    rw [h012222]
    all_goals ring
  have h1123 : gap P [1,1,2,3] = 20 * gap P [2,3] := by
    rw [gap_one]
    norm_num
    rw [h123]
    all_goals ring
  have h01223 : gap P [0,1,2,2,3] = 48 * gap P [2,3] + 6 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [1,2,1,3] [1,1,2,3] (by decide)]
    rw [h0223]
    rw [h1123]
    rw [h1222]
    all_goals ring
  have h002223 : gap P [0,0,2,2,2,3] = 144 * gap P [2,3] + 38 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,2,2,2,3] (by simp)]
    rw [gap_perm P [0,2,1,2,3] [0,1,2,2,3] (by decide)]
    rw [gap_perm P [0,2,2,1,3] [0,1,2,2,3] (by decide)]
    rw [h01223]
    rw [h02222]
    all_goals ring
  have h114 : gap P [1,1,4] = 12 * gap P [4] := by
    rw [gap_one]
    norm_num
    rw [h14]
    all_goals ring
  have h0124 : gap P [0,1,2,4] = 15 * gap P [4] + 5 * gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [h024]
    rw [h114]
    rw [h123]
    all_goals ring
  have h00224 : gap P [0,0,2,2,4] = 30 * gap P [4] + 18 * gap P [2,3] + gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,2,2,4] (by simp)]
    rw [gap_perm P [0,2,1,4] [0,1,2,4] (by decide)]
    rw [h0124]
    rw [h0223]
    all_goals ring
  have h0133 : gap P [0,1,3,3] = 10 * gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [1,3,2] [1,2,3] (by decide)]
    rw [h033]
    rw [h123]
    all_goals ring
  have h00233 : gap P [0,0,2,3,3] = 26 * gap P [2,3] + 2 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,2,3,3] (by simp)]
    rw [gap_perm P [0,2,3,2] [0,2,2,3] (by decide)]
    rw [h0133]
    rw [h0223]
    all_goals ring
  have h015 : gap P [0,1,5] = 4 * gap P [4] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [h05]
    rw [h14]
    all_goals ring
  have h0025 : gap P [0,0,2,5] = 7 * gap P [4] + gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,2,5] (by simp)]
    rw [h015]
    rw [h024]
    all_goals ring
  have h0034 : gap P [0,0,3,4] = 3 * gap P [4] + 3 * gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,3,4] (by simp)]
    rw [h024]
    rw [h033]
    all_goals ring
  have h006 : gap P [0,0,6] = gap P [4] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,6] (by simp)]
    rw [h05]
    all_goals ring
  have h111222 : gap P [1,1,1,2,2,2] = 210 * gap P [2,2,2] := by
    rw [gap_one]
    norm_num
    rw [h11222]
    all_goals ring
  have h0112222 : gap P [0,1,1,2,2,2,2] = 1120 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [1,0,2,2,2,2] [0,1,2,2,2,2] (by decide)]
    rw [gap_perm P [1,1,2,1,2,2] [1,1,1,2,2,2] (by decide)]
    rw [gap_perm P [1,1,2,2,1,2] [1,1,1,2,2,2] (by decide)]
    rw [gap_perm P [1,1,2,2,2,1] [1,1,1,2,2,2] (by decide)]
    rw [h012222]
    rw [h111222]
    all_goals ring
  have h00122222 : gap P [0,0,1,2,2,2,2,2] = 6300 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,1,2,2,2,2,2] (by simp)]
    rw [gap_perm P [0,1,2,1,2,2,2] [0,1,1,2,2,2,2] (by decide)]
    rw [gap_perm P [0,1,2,2,1,2,2] [0,1,1,2,2,2,2] (by decide)]
    rw [gap_perm P [0,1,2,2,2,1,2] [0,1,1,2,2,2,2] (by decide)]
    rw [gap_perm P [0,1,2,2,2,2,1] [0,1,1,2,2,2,2] (by decide)]
    rw [h0022222]
    rw [h0112222]
    all_goals ring
  have h000222222 : gap P [0,0,0,2,2,2,2,2,2] = 37800 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,2,2,2,2,2,2] (by simp)]
    rw [gap_negative P [0,-1,2,2,2,2,2,2] (by simp)]
    rw [gap_perm P [0,0,2,1,2,2,2,2] [0,0,1,2,2,2,2,2] (by decide)]
    rw [gap_perm P [0,0,2,2,1,2,2,2] [0,0,1,2,2,2,2,2] (by decide)]
    rw [gap_perm P [0,0,2,2,2,1,2,2] [0,0,1,2,2,2,2,2] (by decide)]
    rw [gap_perm P [0,0,2,2,2,2,1,2] [0,0,1,2,2,2,2,2] (by decide)]
    rw [gap_perm P [0,0,2,2,2,2,2,1] [0,0,1,2,2,2,2,2] (by decide)]
    rw [h00122222]
    all_goals ring
  have h11123 : gap P [1,1,1,2,3] = 120 * gap P [2,3] := by
    rw [gap_one]
    norm_num
    rw [h1123]
    all_goals ring
  have h011223 : gap P [0,1,1,2,2,3] = 336 * gap P [2,3] + 42 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [1,0,2,2,3] [0,1,2,2,3] (by decide)]
    rw [gap_perm P [1,1,2,1,3] [1,1,1,2,3] (by decide)]
    rw [h01223]
    rw [h11123]
    rw [h11222]
    all_goals ring
  have h0012223 : gap P [0,0,1,2,2,2,3] = 1152 * gap P [2,3] + 304 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,1,2,2,2,3] (by simp)]
    rw [gap_perm P [0,1,2,1,2,3] [0,1,1,2,2,3] (by decide)]
    rw [gap_perm P [0,1,2,2,1,3] [0,1,1,2,2,3] (by decide)]
    rw [h002223]
    rw [h011223]
    rw [h012222]
    all_goals ring
  have h00022223 : gap P [0,0,0,2,2,2,2,3] = 4608 * gap P [2,3] + 1916 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,2,2,2,2,3] (by simp)]
    rw [gap_negative P [0,-1,2,2,2,2,3] (by simp)]
    rw [gap_perm P [0,0,2,1,2,2,3] [0,0,1,2,2,2,3] (by decide)]
    rw [gap_perm P [0,0,2,2,1,2,3] [0,0,1,2,2,2,3] (by decide)]
    rw [gap_perm P [0,0,2,2,2,1,3] [0,0,1,2,2,2,3] (by decide)]
    rw [h0012223]
    rw [h0022222]
    all_goals ring
  have h1114 : gap P [1,1,1,4] = 60 * gap P [4] := by
    rw [gap_one]
    norm_num
    rw [h114]
    all_goals ring
  have h01124 : gap P [0,1,1,2,4] = 90 * gap P [4] + 30 * gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [1,0,2,4] [0,1,2,4] (by decide)]
    rw [h0124]
    rw [h1114]
    rw [h1123]
    all_goals ring
  have h001224 : gap P [0,0,1,2,2,4] = 210 * gap P [4] + 126 * gap P [2,3] + 7 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,1,2,2,4] (by simp)]
    rw [gap_perm P [0,1,2,1,4] [0,1,1,2,4] (by decide)]
    rw [h00224]
    rw [h01124]
    rw [h01223]
    all_goals ring
  have h0002224 : gap P [0,0,0,2,2,2,4] =
      630 * gap P [4] + 522 * gap P [2,3] + 59 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,2,2,2,4] (by simp)]
    rw [gap_negative P [0,-1,2,2,2,4] (by simp)]
    rw [gap_perm P [0,0,2,1,2,4] [0,0,1,2,2,4] (by decide)]
    rw [gap_perm P [0,0,2,2,1,4] [0,0,1,2,2,4] (by decide)]
    rw [h001224]
    rw [h002223]
    all_goals ring
  have h01133 : gap P [0,1,1,3,3] = 60 * gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [1,0,3,3] [0,1,3,3] (by decide)]
    rw [gap_perm P [1,1,3,2] [1,1,2,3] (by decide)]
    rw [h0133]
    rw [h1123]
    all_goals ring
  have h001233 : gap P [0,0,1,2,3,3] = 182 * gap P [2,3] + 14 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,1,2,3,3] (by simp)]
    rw [gap_perm P [0,1,2,3,2] [0,1,2,2,3] (by decide)]
    rw [h00233]
    rw [h01133]
    rw [h01223]
    all_goals ring
  have h0002233 : gap P [0,0,0,2,2,3,3] = 652 * gap P [2,3] + 104 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,2,2,3,3] (by simp)]
    rw [gap_negative P [0,-1,2,2,3,3] (by simp)]
    rw [gap_perm P [0,0,2,1,3,3] [0,0,1,2,3,3] (by decide)]
    rw [gap_perm P [0,0,2,2,3,2] [0,0,2,2,2,3] (by decide)]
    rw [h001233]
    rw [h002223]
    all_goals ring
  have h0115 : gap P [0,1,1,5] = 20 * gap P [4] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_perm P [1,0,5] [0,1,5] (by decide)]
    rw [h015]
    rw [h114]
    all_goals ring
  have h00125 : gap P [0,0,1,2,5] = 42 * gap P [4] + 6 * gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,1,2,5] (by simp)]
    rw [h0025]
    rw [h0115]
    rw [h0124]
    all_goals ring
  have h000225 : gap P [0,0,0,2,2,5] = 114 * gap P [4] + 30 * gap P [2,3] + gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,2,2,5] (by simp)]
    rw [gap_negative P [0,-1,2,2,5] (by simp)]
    rw [gap_perm P [0,0,2,1,5] [0,0,1,2,5] (by decide)]
    rw [h00125]
    rw [h00224]
    all_goals ring
  have h00134 : gap P [0,0,1,3,4] = 18 * gap P [4] + 18 * gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,1,3,4] (by simp)]
    rw [h0034]
    rw [h0124]
    rw [h0133]
    all_goals ring
  have h000234 : gap P [0,0,0,2,3,4] = 48 * gap P [4] + 62 * gap P [2,3] + 3 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,2,3,4] (by simp)]
    rw [gap_negative P [0,-1,2,3,4] (by simp)]
    rw [h00134]
    rw [h00224]
    rw [h00233]
    all_goals ring
  have h0016 : gap P [0,0,1,6] = 5 * gap P [4] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,1,6] (by simp)]
    rw [h006]
    rw [h015]
    all_goals ring
  have h00026 : gap P [0,0,0,2,6] = 12 * gap P [4] + gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,2,6] (by simp)]
    rw [gap_negative P [0,-1,2,6] (by simp)]
    rw [h0016]
    rw [h0025]
    all_goals ring
  have h000333 : gap P [0,0,0,3,3,3] = 78 * gap P [2,3] + 6 * gap P [2,2,2] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,3,3,3] (by simp)]
    rw [gap_negative P [0,-1,3,3,3] (by simp)]
    rw [gap_perm P [0,0,3,2,3] [0,0,2,3,3] (by decide)]
    rw [gap_perm P [0,0,3,3,2] [0,0,2,3,3] (by decide)]
    rw [h00233]
    all_goals ring
  have h00035 : gap P [0,0,0,3,5] = 10 * gap P [4] + 4 * gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,3,5] (by simp)]
    rw [gap_negative P [0,-1,3,5] (by simp)]
    rw [h0025]
    rw [h0034]
    all_goals ring
  have h00044 : gap P [0,0,0,4,4] = 6 * gap P [4] + 6 * gap P [2,3] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,4,4] (by simp)]
    rw [gap_negative P [0,-1,4,4] (by simp)]
    rw [gap_perm P [0,0,4,3] [0,0,3,4] (by decide)]
    rw [h0034]
    all_goals ring
  have h0007 : gap P [0,0,0,7] = gap P [4] := by
    rw [gap_zero]
    norm_num [Finset.sum_range_succ]
    rw [gap_negative P [-1,0,7] (by simp)]
    rw [gap_negative P [0,-1,7] (by simp)]
    rw [h006]
    all_goals ring
  exact ⟨h0022222, h002223, h00224, h00233, h0025, h0034, h006,
    h000222222, h00022223, h0002224, h0002233, h000225, h000234, h00026,
    h000333, h00035, h00044, h0007⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
