import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointCuspDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointCuspSix
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCuspKappa

/-! Take the difference on the same top kappa pairing for marked surfaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint

open WP.External WP.NefFoundations

open Cutting

theorem cusp_gap (P : PsiTheory) (n : ℕ) :
    cuspBackground (gap P) n =
      geometricKappaSum 2 (List.replicate n 0) - kappaPsiSum P 2 (List.replicate n 0) := by
  have h : deficit 2 (List.replicate n 0) = 3+n := by
    simp [deficit, dimension]
    omega
  rw [geometricKappaSum, kappaPsiSum, h, cuspBackground]
  simp only [gap, sub_mul, Finset.sum_sub_distrib, pure]

theorem cusp_gap_zero (w : CuspReadings) (P : PsiTheory) (n : ℕ) (hn : 0 < n) :
    cuspBackground (gap P) n = 0 := by
  rw [cusp_gap, cusp_identifies_kappa w P hn (by unfold Stable; omega), sub_self]

theorem first_cusp (P : PsiTheory) :
    (4 : ℕ).factorial * cuspBackground (gap P) 1 =
      11 * gap P [4] - 38 * gap P [2,3] + 14 * gap P [2,2,2] := by
  have h := exact_row (gap P) (gap_zero P) (gap_one P) (gap_perm P) 0 (by decide)
  change (4 : ℕ).factorial * weightedBackground (gap P) 4 =
    14 * gap P [2,2,2] - 38 * gap P [2,3] + 11 * gap P [4] at h
  change (4 : ℕ).factorial * weightedBackground (gap P) 4 = _
  rw [h]
  ring

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePoint
