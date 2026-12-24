import Papers.WP.Proof.Statements.Coefficients
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextSums
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointOnePointSmallBackgrounds

/-! Exact one-point intersections with three logarithmic insertions. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External
variable (P : PsiTheory)

theorem numeric (g k : ℕ) (hg : 1 ≤ g) (hk : k ≤ 3 * g - 2) :
    mixedJ P g k = (3 * g - 2 - k).factorial * kappaPsiSum P g [k] := by
  have hm := mixed_transform P g [k] (by simp [Stable]; omega)
    (by simpa [dimension] using hk)
  change mixedBracket P g [k] /
    ((4 : ℝ) ^ ([k].sum) * (2 * Real.pi ^ 2) ^ (deficit g [k])) =
      ([k].map (fun i => (oddFactorial i : ℝ))).prod * kappaPsiSum P g [k] at hm
  have hd : deficit g [k] = 3 * g - 2-k := by simp [deficit,dimension]
  rw [hd] at hm
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    List.sum_singleton] at hm
  have ho : (oddFactorial k : ℝ) ≠ 0 := by exact_mod_cast oddFactorial_ne_zero k
  rw [mixedJ,bracketB,(div_eq_iff (by positivity)).mp hm]
  field_simp

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
